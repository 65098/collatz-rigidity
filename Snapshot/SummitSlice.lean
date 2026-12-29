-- Lean 4.19 / 4.30.0-rc2. Exact binary image of consecutive odd indices.
import SummitResidue
import RealWindow
namespace SummitSlice
open SummitRuns SummitResidue SummitRunCount CrossScale Clock24 GuardSummit
open PrimitiveRoots FloorUnion OddCharge WordCover Classical

-- Different slopes cannot meet after h steps at these heights.
theorem separate {x y h : Nat} (l : x+2^h≤3*y)
    (p : odds x h<odds y h) : run x h<run y h := by
  obtain ⟨a,e,v⟩ := RealWindow.offset x h
  obtain ⟨b,f,_⟩ := RealWindow.offset y h
  have u := Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) v
  have z := Nat.two_pow_pos h
  have c := Nat.mul_le_mul_left (3^odds x h) l
  rw [Nat.mul_add,← Nat.mul_assoc (3^_) 3,← Nat.pow_succ] at c
  have t := Nat.le_trans c (Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide : 0<3) p))
  apply Nat.lt_of_mul_lt_mul_left (a:=2^h)
  omega

theorem adjacent {x h : Nat} (v : 2^h≤x) :
    (run x h≠run (x+1) h ↔ Bad h (x%2^h)) := by
  refine ⟨project,?_⟩
  intro b e
  have pos := Nat.two_pow_pos h
  have l : odds x h=odds (x+1) h := by
    rcases Nat.lt_trichotomy (odds x h) (odds (x+1) h) with p|p|p
    · exact False.elim (Nat.ne_of_lt (separate (by omega) p) e)
    · exact p
    · exact False.elim (Nat.ne_of_lt (separate (by omega) p) e.symm)
  obtain ⟨u,r⟩ := DeepFork.shadow (x%2^h) (x/2^h) h
  obtain ⟨w,t⟩ := DeepFork.shadow (x%2^h+1) (x/2^h) h
  rw [Nat.mod_add_div] at u r
  rw [Nat.add_right_comm,Nat.mod_add_div] at w t
  have q := u.symm.trans (l.trans w)
  rw [q] at r
  exact b ⟨by omega,q⟩

theorem edge {n d : Nat} (o : n%2=1) (l : 2≤d) (hi : d≤n) :
    (¬Edge n d ↔ Bad (d+1) (start n%2^(d+1))) := by
  have h : 2^(d+1)≤start n := by
    have v := Nat.le_trans (Nat.pow_le_pow_left (by decide : 2≤3) d)
      (Nat.pow_le_pow_right (by decide : 0<3) hi)
    have p := Nat.two_pow_pos d
    unfold start;rw [Nat.pow_succ,Nat.pow_succ];omega
  rw [← adjacent h]
  refine ⟨fun a p => a (reduce o l p),?_⟩
  intro a p
  have z : 3^n%4=3 := by
    have c (i : Nat) : 3^(2*i)%4=1 := by
      induction i with
      | zero => decide
      | succ i ih => rw [Nat.mul_succ,Nat.pow_add];omega
    rw [show n=2*(n/2)+1 by omega,Nat.pow_succ];have := c (n/2);omega
  have g := RiseReturn.later (RiseReturn.start z).1 l
  unfold RiseReturn.Join at g
  rw [← Nat.pow_succ'] at g
  have u : run (start n) 1=3^(n+1)-1 := by simp [start,run,T]
  have v : run (start n+1) 1=3^(n+2)-1 := by
    change T (start n+1)=_
    unfold start T;rw [Nat.pow_succ 3 (n+1),Nat.pow_succ 3 n];split <;> omega
  apply a
  rw [Nat.add_comm d 1,shifted,shifted (start n+1),u,v]
  exact g.symm.trans p

def code (s m i : Nat) := point s (m+3) i/16

theorem digit {s : Nat} (o : s%2=1) (m i : Nat) :
    point s (m+3) i=16*code s m i ∧ code s m i<2^m := by
  have a (k : Nat) : 3^(2*k)%8=1 := by
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.mul_succ,Nat.pow_add];omega
  have z : 3^(Index s i+1)%8=1 := by
    rw [show Index s i+1=2*((Index s i+1)/2) by unfold Index;omega];exact a _
  have w : 2^(m+3+1)=16*2^m := by rw [show m+3+1=m+4 by omega,Nat.pow_add,Nat.mul_comm]
  have q := Nat.mod_add_div (start (Index s i)) (2^(m+3+1))
  have t := Nat.mod_lt (start (Index s i)) (Nat.two_pow_pos (m+3+1))
  unfold code point start
  unfold start at q t
  rw [w,Nat.mul_assoc] at q
  rw [w] at t ⊢
  omega

theorem inj {s m i j : Nat} (o : s%2=1) (u : i<2^m) (v : j<2^m)
    (e : code s m i=code s m j) : i=j := by
  have p : point s (m+3) i=point s (m+3) j := by rw [(digit o m i).1,(digit o m j).1,e]
  rcases Nat.lt_trichotomy i j with h|h|h
  · exact False.elim (apart h v p)
  · exact h
  · exact False.elim (apart h u p.symm)

theorem complement (P : Nat → Prop) (N : Nat) :
    tally P N+tally (fun i => ¬P i) N=N := by
  unfold tally
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [bill,bill]
    by_cases h : P n <;> simp only [bit,h,not_true,not_false_eq_true,if_true,if_false] at * <;> omega

theorem perm {s : Nat} (o : s%2=1) (m : Nat) (P : Nat → Prop) :
    tally (fun i => P (code s m i)) (2^m)=tally P (2^m) := by
  have t (Q : Nat → Prop) : tally (fun i => Q (code s m i)) (2^m) ≤ tally Q (2^m) := by
    rw [← Nat.one_mul (tally Q _)]
    apply sumCover _ _ (fun j i => code s m i=j)
    · intro i _ p;exact ⟨_,(digit o m i).2,p,rfl⟩
    · intro j _ _
      apply cover _ (fun _ i => code s m i=j)
      · exact fun _ _ p => ⟨0,by decide,p⟩
      · exact fun _ _ _ u _ v a b => inj o u v (a.trans b.symm)
  have a := complement P (2^m)
  have b := complement (fun i => P (code s m i)) (2^m)
  have c := t P
  have d := t (fun i => ¬P i)
  omega

def slice (m : Nat) (j : Nat) := Bad (m+4) (16*j)
theorem exactCount {s : Nat} (m : Nat) (o : s%2=1) (hi : m+3≤s) :
    tally (fun i => ¬Edge (Index s i) (m+3)) (2^m)=tally (slice m) (2^m) := by
  have e : (fun i => ¬Edge (Index s i) (m+3))=(fun i => slice m (code s m i)) := by
    funext i
    apply propext
    rw [edge (by unfold Index;omega) (by omega) (by unfold Index;omega)]
    change Bad (m+4) (point s (m+3) i) ↔ _
    rw [(digit o m i).1]
    rfl
  rw [e,perm o]
#print axioms adjacent
#print axioms edge
#print axioms digit
#print axioms perm
#print axioms exactCount
end SummitSlice
