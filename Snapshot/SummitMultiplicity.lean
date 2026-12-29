-- Lean 4.19 / 4.30.0-rc2. Two prior equal endpoints, not necessarily adjacent.
import SummitDistinct
namespace SummitMultiplicity
open SummitRuns SummitRunCount SummitDistinct CrossScale Clock24 GuardSummit
open PrimitiveRoots FloorUnion OddCharge WordCover Classical SummitSlice

def Repeat (f : Nat → Nat) (i : Nat) := 2≤tally (fun j => f j=f i) i

theorem cut (Q : Nat → Prop) (M : Nat) :
    tally (fun i => Q i ∧ 2≤tally Q i) M+min 2 (tally Q M)=tally Q M := by
  induction M with
  | zero => rfl
  | succ n ih =>
    have t (P : Nat → Prop) : tally P (n+1) = tally P n + bit (P n) := rfl
    rw [t,t]
    by_cases a : Q n <;> by_cases b : 2≤tally Q n <;> simp only [bit,a,b,true_and,false_and,
      if_true,if_false] <;> omega

theorem mass (P : Nat → Prop) (f : Nat → Nat) (N M : Nat) (b : ∀ i<N, f i<M) :
    bill (fun w => tally (fun i => P i ∧ f i=w) N) M=tally P N := by
  unfold tally
  rw [TripleAverage.swap (fun w i => bit (P i ∧ f i=w))]
  have h (i : Nat) (l : i<N) :
      bill (fun w => bit (P i ∧ f i=w)) M=bit (P i) := by
    have a := b i l
    clear b
    induction M with
    | zero => omega
    | succ m ih =>
      rw [bill]
      by_cases r : f i=m
      · have t : bill (fun w => bit (P i ∧ f i=w)) m≤bill (fun _ => 0) m := by
          apply HubVariance.mono;intro w v
          simp [bit,show f i≠w by omega]
        rw [Competition.empty] at t
        rw [Nat.eq_zero_of_le_zero t];simp [r]
      · rw [ih (by omega)];simp [bit,r]
  exact Nat.le_antisymm (HubVariance.mono _ _ _ fun i l => Nat.le_of_eq (h i l))
    (HubVariance.mono _ _ _ fun i l => Nat.le_of_eq (h i l).symm)

theorem charge (P : Nat → Prop) (f : Nat → Nat) (N : Nat)
    (t : ∀ w, tally (fun i => P i ∧ f i=w) N≤2) :
    tally P N+tally (Repeat f) N ≤ N := by
  have b : ∃ M, ∀ i<N, f i<M := by
    clear t
    induction N with
    | zero => exact ⟨0, by intros;omega⟩
    | succ n ih =>
      obtain ⟨m,l⟩ := ih
      refine ⟨m+f n+1,?_⟩
      intro i r
      by_cases h : i=n
      · subst i;omega
      · have := l i (by omega);omega
  obtain ⟨M,h⟩ := b
  have u : tally (fun _ => True) N=N := by
    clear h t
    induction N with
    | zero => rfl
    | succ n ih => unfold tally at *; rw [bill,ih];simp [bit]
  apply Nat.le_trans _ (Nat.le_of_eq u)
  rw [← mass P f N M h,← mass (Repeat f) f N M h,← mass (fun _ => True) f N M h,
    ← TripleAverage.add]
  apply HubVariance.mono
  intro w _
  have l : tally (fun i => P i ∧ f i=w) N ≤ tally (fun i => f i=w) N := by
    apply HubVariance.mono
    intro i _
    by_cases a : f i=w <;> simp [bit,a] <;> split <;> omega
  have r : (fun i => Repeat f i ∧ f i=w)=(fun i => f i=w ∧ 2≤tally (fun j => f j=w) i) := by
    funext i
    by_cases a : f i=w <;> simp [Repeat,a]
  rw [r]
  simp only [true_and]
  have := t w
  have := cut (fun j => f j=w) N
  omega

theorem lower (s d N : Nat) (hi : 2*d≤s) (A : Nat → Nat)
    (g : ∀ i<N, Family (A i) (Index s i)) :
    tally (Repeat (F s d)) N ≤ tally (fun i => Drop (A i) (Index s i) d) N := by
  have c := charge _ _ _ (two s d N hi A g)
  have a := complement (Keep s d N A) N
  apply Nat.le_trans (show tally (Repeat (F s d)) N≤tally (fun i => ¬Keep s d N A i) N by omega)
  apply HubVariance.mono
  intro i _
  by_cases b : ¬Keep s d N A i
  · simp [bit,b,drops g b]
  · simp [bit,b]

theorem consecutive (f : Nat → Nat) {i : Nat} (p : f i=f (i+1)) (q : f (i+1)=f (i+2)) :
    Repeat f (i+2) := by
  unfold Repeat tally
  rw [bill,bill]
  simp only [bit,if_pos (p.trans q),if_pos q]
  omega

def pair (m j : Nat) := ¬slice m j ∧ ¬slice m ((9*j+1)%2^m)

theorem next {s : Nat} (o : s%2=1) (m i : Nat) :
    code s m (i+1)=(9*code s m i+1)%2^m := by
  have a : start (Index s (i+1))=9*start (Index s i)+16 := by
    unfold start
    rw [show Index s (i+1)+1=Index s i+1+2 by unfold Index;omega,Nat.pow_add]
    have : 0<3^(Index s i+1) := Nat.pow_pos (by decide)
    omega
  have z := Nat.mod_add_div (start (Index s i)) (2^(m+3+1))
  have h := (digit o m i).1
  have k := (digit o m (i+1)).1
  unfold SummitResidue.point at h k
  rw [h] at z
  let x := start (Index s i)/2^(m+3+1)
  have b : start (Index s (i+1))=16*(9*code s m i+1)+2^(m+3+1)*(9*x) := by
    rw [a,Nat.mul_left_comm (2^_) 9];unfold x;omega
  rw [b,Nat.add_mul_mod_self_left,show 2^(m+3+1)=16*2^m by
    rw [show m+3+1=m+4 by omega,Nat.pow_add,Nat.mul_comm],Nat.mul_mod_mul_left] at k
  omega

theorem sync {s : Nat} (o : s%2=1) (m : Nat) (hi : m+3≤s) (i : Nat) :
    (¬slice m (code s m i) ↔ F s (m+3) i=F s (m+3) (i+1)) := by
  have t := edge (n:=Index s i) (d:=m+3) (by unfold Index;omega) (by omega) (by unfold Index;omega)
  change (¬Edge _ _ ↔ SummitResidue.Bad (m+4) (SummitResidue.point s (m+3) i)) at t
  rw [(digit o m i).1] at t
  change (¬Edge _ _ ↔ slice m (code s m i)) at t
  rw [← t,Classical.not_not]
  unfold Edge F
  rw [show Index s i+2=Index s (i+1) by unfold Index;omega]

theorem double (s m : Nat) (o : s%2=1) (hi : 2*(m+3)≤s) (A : Nat → Nat)
    (g : ∀ i<2^m+2, Family (A i) (Index s i)) :
    tally (pair m) (2^m) ≤ tally (fun i => Drop (A i) (Index s i) (m+3)) (2^m+2) := by
  apply Nat.le_trans _ (lower s (m+3) _ hi A g)
  rw [← perm o m (pair m),← Nat.one_mul (tally (Repeat _) _)]
  apply sumCover _ _ (fun j i => i+2=j)
  · intro i l p
    unfold pair at p
    rw [← next o] at p
    exact ⟨i+2,by omega,consecutive _ ((sync o m (by omega) i).mp p.1)
      ((sync o m (by omega) (i+1)).mp p.2),rfl⟩
  · intro j _ _
    apply cover _ (fun _ i => i+2=j)
    · exact fun _ _ p => ⟨0,by decide,p⟩
    · exact fun _ _ _ _ _ _ a b => by omega
#print axioms lower
#print axioms next
#print axioms double
end SummitMultiplicity
