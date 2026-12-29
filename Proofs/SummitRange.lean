import Proofs.SummitPacking
import GuardSummit
import Proofs.GuardSparse

namespace SummitRange
open CrossScale Clock24 WordCover OddCharge GuardSummit GuardSparse PrimitiveRoots Classical

/-- Each root and time bucket can account for at most one exponent. -/
theorem partialCount {D B K : Nat} (P : Nat → Prop)
    (h : ∀ i<D, P i → ∃ a<B, ∃ t<K*(D+1), run a t=3^(2*D+1+2*i)-1) :
    tally P D≤B*K := by
  unfold tally
  apply FloorUnion.cover P
    (fun j i => ∃ t, t/(D+1)=j/B ∧ run (j%B) t=3^(2*D+1+2*i)-1)
  · intro i hi hit
    obtain ⟨a,p,t,q,e⟩ := h i hi hit
    have lt : t/(D+1)<K := (Nat.div_lt_iff_lt_mul (Nat.succ_pos D)).mpr q
    have le := Nat.mul_le_mul_left B (Nat.succ_le_of_lt lt)
    rw [Nat.mul_succ] at le
    refine ⟨a+B*(t/(D+1)),by omega,t,?_,?_⟩
    · rw [Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt p,Nat.zero_add]
    · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p,e]
  · rintro j _ i _ k _ ⟨t,v,e⟩ ⟨s,w,f⟩
    have eq := (SummitPacking.bucket (D:=D) (by omega) (by omega) e f (v.trans w.symm)).2
    omega

theorem count {D B K : Nat}
    (h : ∀ i<D, ∃ a<B, ∃ t<K*(D+1), run a t=3^(2*D+1+2*i)-1) :
    D≤B*K := by
  have ones (n : Nat) : tally (fun _ => True) n=n := by
    unfold tally
    induction n with
    | zero => rfl
    | succ n ih => rw [bill,ih];simp [bit]
  rw [← ones D]
  exact partialCount _ (fun i hi _ => h i hi)

theorem budget {D B K : Nat} (pos : 0<D)
    (h : ∀ i<D, ∀ a, Family a (2*D+1+2*i) →
      a<B ∧ ∃ t<K*(D+1), run a t=3^(2*D+1+2*i)-1) :
    D≤B*K := by
  apply count
  intro i l
  obtain ⟨a,p⟩ := summit (n:=2*D+1+2*i) (by omega) (by omega)
  exact ⟨a,h i l a p⟩

/-- A large least unit root or no visit strictly before the deadline. -/
def LargeOrLate (D B K i : Nat) :=
  ∃ a, Family a (2*D+1+2*i) ∧
    (B≤a ∨ ∀ t, run a t=3^(2*D+1+2*i)-1 → K*(D+1)≤t)

theorem deficit (D B K : Nat) : D-B*K≤tally (LargeOrLate D B K) D := by
  let P := LargeOrLate D B K
  have upper : tally (fun i => ¬P i) D ≤ B*K := by
    apply partialCount
    intro i hi no
    obtain ⟨a,f⟩ := summit (n:=2*D+1+2*i) (by omega) (by omega)
    have small : a<B := Nat.lt_of_not_ge fun b => no ⟨a,f,.inl b⟩
    refine ⟨a,small,?_⟩
    apply Classical.byContradiction
    intro none
    exact no ⟨a,f,.inr fun t e => Nat.le_of_not_gt fun lt => none ⟨t,lt,e⟩⟩
  have total (n : Nat) : tally P n + tally (fun i => ¬P i) n=n := by
    unfold tally
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [bill,bill,Nat.add_add_add_comm,ih]
      by_cases h : P n <;> simp [bit,h] <;> omega
  change D-B*K≤tally P D
  have := total D
  omega

theorem late {D B K : Nat} (h : B*K<D) :
    ∃ i<D, ∃ a, Family a (2*D+1+2*i) ∧
      (B≤a ∨ ∀ t, run a t=3^(2*D+1+2*i)-1 → K*(D+1)≤t) := by
  apply Classical.byContradiction
  intro no
  have zero : tally (LargeOrLate D B K) D ≤ bill (fun _ => 0) D := by
    unfold tally
    apply HubVariance.mono
    intro i l
    have bad : ¬LargeOrLate D B K i := fun g => no ⟨i,l,g⟩
    simp [bit,bad]
  rw [Competition.empty] at zero
  have := deficit D B K
  omega

theorem superlinear (B K L : Nat) :
    ∃ n>L, n%2=1 ∧ ∃ a, Family a n ∧
      (B≤a ∨ ∀ t, run a t=3^n-1 → K*n<t) := by
  let M := 4*K+1
  let D := B*M+L+1
  have d : L<D := by unfold D;omega
  obtain ⟨i,h,a,f,g⟩ := late (show B*M<D by unfold D;omega)
  refine ⟨2*D+1+2*i,by omega,by omega,a,f,?_⟩
  rcases g with b|q
  · exact .inl b
  right
  intro t e
  have u := Nat.mul_le_mul_left K (show 2*D+1+2*i≤4*(D+1) by omega)
  rw [← Nat.mul_assoc,Nat.mul_comm K 4] at u
  exact Nat.lt_of_le_of_lt u (Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right (show 4*K<M by unfold M;omega) (Nat.succ_pos D)) (q t e))

end SummitRange
