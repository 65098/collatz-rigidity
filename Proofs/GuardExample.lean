import GuardTreeTest
import Proofs.GuardSparse

namespace GuardExample

theorem survivor : GuardSparse.Candidates 2147483647 :=
  ⟨by unfold GuardTwo.Four; decide, GuardSparse.restrict GuardTreeTest.sample (by
    have h := Nat.log2_self_le (by decide : (2147483647:Nat) ≠ 0)
    apply Nat.le_of_not_gt
    intro l
    have r := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) l) h
    exact (by decide : ¬(2:Nat)^39 ≤ 2147483647) r)⟩

end GuardExample
