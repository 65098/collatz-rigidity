-- Lean 4.19 and 4.30.0-rc2. Fixed-clock packing, no analytic hypotheses.
import SummitConflict
import RiseGain
namespace SummitRuns
open CrossScale Clock24 FloorRoot GuardSummit SummitConflict StableEntry
open OddCharge WordCover PrimitiveRoots FloorUnion Classical

def peak (n : Nat) := 3^n-1
def Edge (n d : Nat) := run (peak n) d=run (peak (n+2)) d
def start (n : Nat) := 2*(3^(n+1)-1)

-- Adjacent ordinary integers feed a pair of successive odd-indexed peaks.
theorem reduce {n d : Nat} (o : n%2=1) (l : 2≤d)
    (p : run (start n) (d+1)=run (start n+1) (d+1)) : Edge n d := by
  have odd (k : Nat) : 3^k%2=1 := by
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ];omega
  have z : 3^n%4=3 := by
    have h (i : Nat) : 3^(2*i)%4=1 := by
      induction i with
      | zero => decide
      | succ i ih => rw [Nat.mul_succ,Nat.pow_add];omega
    rw [show n=2*(n/2)+1 by omega,Nat.pow_succ]
    have := h (n/2)
    omega
  have e : run (start n) 1=3^(n+1)-1 := by simp [start,run,T]
  have f : run (start n+1) 1=3^(n+2)-1 := by
    change T (start n+1)=_
    have := odd (n+1)
    unfold start T;rw [Nat.pow_succ 3 (n+1)];split <;> omega
  rw [Nat.add_comm d 1,shifted,shifted (start n+1),e,f] at p
  have g := RiseReturn.later (RiseReturn.start z).1 l
  unfold RiseReturn.Join at g
  rw [← Nat.pow_succ'] at g
  exact g.trans p

theorem plus {a b n m d : Nat} (f : Family a n) (g : Family b m)
    (ga : Guard a a) (gb : Guard b b)
    (h : run (peak n) d=run (peak m) d) : a=b := by
  obtain ⟨_,u,_,_,_,_,⟨i,p⟩,_⟩ := f
  obtain ⟨_,v,_,_,_,_,⟨j,q⟩,_⟩ := g
  have e : run a (i+d)=run b (j+d) := by rw [shifted,shifted b,p,q];exact h
  exact Nat.le_antisymm (ga _ b _ v e.symm) (gb _ a _ u e)

-- P can pick one representative per distinct guarded root, or all guarded
-- non-eventually-periodic roots, with repetitions ruled out by clash.
theorem pack (N : Nat) (P : Nat → Prop) (f : Nat → Nat)
    (unique : ∀ i<N, ∀ j<N, P i → P j → f i=f j → i=j) :
    tally P N ≤ tally (fun i => i=0 ∨ f (i-1)≠f i) N := by
  let Q := fun i => i=0 ∨ f (i-1)≠f i
  have h : tally P N ≤ 1*tally Q N := by
    apply sumCover _ _ (fun j i => P i ∧ f j=f i)
    · intro i l p
      obtain ⟨j,u,s⟩ := least (P:=fun j => f j=f i) ⟨i,rfl⟩
      have r := s i rfl
      refine ⟨j,by omega,?_,p,u⟩
      by_cases t : j=0
      · exact .inl t
      · exact .inr fun e => Nat.not_le_of_gt (by omega : j-1<j) (s _ (e.trans u))
    · intro j _ _
      apply cover _ (fun _ i => P i ∧ f j=f i)
      · exact fun _ _ p => ⟨0,by decide,p⟩
      · exact fun _ _ i l k r p q => unique i l k r p.1 q.1 (p.2.symm.trans q.2)
  simpa using h

def Index (s i : Nat) := s+2*i
def Miss (s d i : Nat) := i=0 ∨
  run (start (Index s (i-1))) (d+1) ≠ run (start (Index s (i-1))+1) (d+1)

theorem total (N s d : Nat) (o : s%2=1) (l : 2≤d)
    (P : Nat → Prop) (A : Nat → Nat)
    (g : ∀ i<N, P i → Family (A i) (Index s i) ∧ Guard (A i) (A i))
    (distinct : ∀ i<N, ∀ j<N, P i → P j → A i=A j → i=j) :
    tally P N ≤ tally (Miss s d) N := by
  let f := fun i => run (peak (Index s i)) d
  have b := pack N P f (fun i p j q x y h => distinct i p j q x y
      (plus (g i p x).1 (g j q y).1 (g i p x).2 (g j q y).2 h))
  apply Nat.le_trans b
  unfold tally
  apply HubVariance.mono
  intro i _
  have v : (i=0 ∨ f (i-1)≠f i) → Miss s d i := by
    intro z
    by_cases t : i=0
    · exact .inl t
    · right;intro a
      have y := reduce (by unfold Index;omega : Index s (i-1)%2=1) l a
      unfold Edge at y
      rw [show Index s (i-1)+2=Index s i by unfold Index;omega] at y
      exact (z.resolve_left t) y
  by_cases m : i=0 ∨ f (i-1)≠f i
  · simp [bit,m,v m]
  · simp [bit,m]

theorem live (N s d : Nat) (o : s%2=1) (l : 2≤d) (A : Nat → Nat)
    (g : ∀ i<N, Family (A i) (Index s i)) :
    tally (fun i => ¬BadEnd (A i)) N ≤ tally (Miss s d) N := by
  let f := fun i => run (peak (Index s i)) d
  have b : ∀ i<N, ∀ j<N, ¬BadEnd (A i) → ¬BadEnd (A j) → f i=f j → i=j := by
    intro i p j q x y h
    by_cases eq : i=j
    · exact eq
    have ne : peak (Index s i)≠peak (Index s j) := by
      have r (a b : Nat) (l : a<b) : peak a<peak b := by
        have v := Nat.pow_le_pow_right (by decide : 0<3) (show a+1≤b by omega)
        rw [Nat.pow_succ] at v
        have : 0<3^a := Nat.pow_pos (by decide)
        unfold peak;omega
      rcases Nat.lt_or_gt_of_ne eq with k|k
      · exact Nat.ne_of_lt (r _ _ (by unfold Index;omega))
      · exact Nat.ne_of_gt (r _ _ (by unfold Index;omega))
    exact False.elim ((clash (g i p) (g j q) ne h).elim x y)
  apply Nat.le_trans (pack N _ f b)
  unfold tally
  apply HubVariance.mono
  intro i _
  by_cases m : i=0 ∨ f (i-1)≠f i
  · have v : Miss s d i := by
      by_cases t : i=0
      · exact .inl t
      · right;intro a
        have y := reduce (by unfold Index;omega : Index s (i-1)%2=1) l a
        unfold Edge at y
        rw [show Index s (i-1)+2=Index s i by unfold Index;omega] at y
        exact (m.resolve_left t) y
    simp [bit,m,v]
  · simp [bit,m]
#print axioms live
#print axioms reduce
#print axioms total
end SummitRuns
