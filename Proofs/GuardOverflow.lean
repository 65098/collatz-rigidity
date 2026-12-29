import Proofs.GuardRepeat
import Proofs.GuardPacking

namespace GuardOverflow
open GuardPacking GuardSparse GateTest CrossScale PrimitiveRoots WordCover OddCharge Classical

/-- A violation of interval capacity certifies a counterexample in this shell.
There is no separate hypothesis on absence of cycles. -/
theorem witness (d k A W : Nat) (depth : k ≤ d)
    (over : W < (k+1)*tally (fun i => Candidates (2^d+i) ∧
      ∀ s≤k, A≤run (2^d+i) s ∧ run (2^d+i) s<A+W) (2^d)) :
    ∃ x, 2^d≤x ∧ x<2^d+2^d ∧ Candidates x ∧ ¬Converges x := by
  apply Classical.byContradiction
  intro none
  let P := fun x => 2^d≤x ∧ x<2^d+2^d ∧ Candidates x ∧
      ∀ s≤k, A≤run x s ∧ run x s<A+W
  have good : ∀ x, P x → Passed d x := by
    rintro x ⟨l,_,⟨u,c⟩,_⟩
    unfold GuardTwo.Four at u
    exact ⟨by omega, restrict c ((Nat.le_log2 (by omega)).mpr l)⟩
  have vis : ∀ x, P x → Visits d k A W x := by
    intro x p
    obtain ⟨l,b,c,h⟩ := p
    refine ⟨id,fun s hs => ⟨Nat.le_trans hs depth,h s hs⟩,?_⟩
    have u := c.1
    unfold GuardTwo.Four at u
    have inj : ∀ i j, i<j → j≤k → run x i≠run x j := by
      intro i j lt hj e
      exact none ⟨x,l,b,c,GuardRepeat.nonconverges (by omega) (good x ⟨l,b,c,h⟩).2
        lt (Nat.le_trans hj depth) e⟩
    intro i hi j hj e
    exact Nat.le_antisymm (Nat.le_of_not_gt fun f => inj j i f hi e.symm)
      (Nat.le_of_not_gt fun f => inj i j f hj e)
  apply Nat.not_le_of_gt over
  refine Nat.le_trans (Nat.mul_le_mul_left _ ?_) (pack P d k A W good vis)
  unfold tally
  apply HubVariance.mono
  intro i hi
  simp [P,hi]

end GuardOverflow
