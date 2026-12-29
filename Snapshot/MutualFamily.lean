-- Lean 4.19.0. Abstract selection using Proofs.PairRetention.scaled.
import Proofs.PairRetention
namespace MutualFamily
open PairRetention PairDelay PrimitiveRoots WordCover OddCharge TripleAverage Classical

theorem next (N A R H : Nat) (P : Nat → Prop) (bad : Nat → Nat → Prop)
    (col : ∀ v<N, A*tally (fun i => bad i v) N ≤ R)
    (mass : H+2*R<A*tally P N) :
    ∃ i<N, P i ∧ H<A*tally (Good P bad i) N := by
  apply Classical.byContradiction
  intro no
  have bound : A*pairs N N (Good P bad) ≤ H*tally P N := by
    unfold pairs tally
    rw [← scale,← scale]
    apply HubVariance.mono
    intro i l
    by_cases p : P i
    · rw [bit,if_pos p,Nat.mul_one]
      exact Nat.le_of_not_lt (fun v => no ⟨i,l,p,v⟩)
    · simp [Good,p,bit,Competition.empty]
  have q := scaled N A R P bad (fun v h _ => col v h)
  have p : 0<tally P N := by
    by_cases z : tally P N=0
    · rw [z,Nat.mul_zero] at mass;omega
    · omega
  have a := Nat.mul_lt_mul_of_pos_right mass p
  rw [Nat.add_mul] at a
  omega

theorem select (N A R : Nat) (P : Nat → Prop) (bad : Nat → Nat → Prop)
    (col : ∀ v<N, A*tally (fun i => bad i v) N ≤ R)
    (m : Nat) (mass : m*(2*R)<A*tally P N) :
    ∃ f : Nat → Nat, (∀ i<m, f i<N ∧ P (f i)) ∧
      ∀ i<m, ∀ j<m, i≠j → ¬bad (f i) (f j) := by
  induction m generalizing P with
  | zero => exact ⟨fun _ => 0,fun i h => by omega,fun i h => by omega⟩
  | succ m ih =>
    rw [Nat.succ_mul] at mass
    obtain ⟨v,l,p,g⟩ := next N A R _ P bad col mass
    obtain ⟨f,a,b⟩ := ih _ g
    refine ⟨fun i => if i=m then v else f i,?_,?_⟩
    · intro i e
      dsimp only
      by_cases w : i=m
      · simpa [w] using And.intro l p
      · rw [if_neg w]
        obtain ⟨t,h⟩ := a i (by omega)
        exact ⟨t,h.2.1⟩
    · intro i r j s u
      dsimp only
      by_cases w : i=m
      · rw [if_pos w,if_neg (show j≠m by omega)]
        exact (a j (by omega)).2.2.2.1
      · rw [if_neg w]
        by_cases z : j=m
        · rw [if_pos z];exact (a i (by omega)).2.2.2.2
        · rw [if_neg z];exact b i (by omega) j (by omega) u
#print axioms select
end MutualFamily
