import FinalGoal
import Proofs.Bridge

namespace MainRoute

/-- 普通考拉兹迭代，包括起点已经为 1 的情形。 -/
def Target : Prop := ∀ x : ℕ, 0 < x → ∃ t : ℕ, TriplePath.orbit x t = 1

theorem fromBound (bound : CollatzGoal.FinalBound) : Target :=
  fun x hx => (CollatzResearch.ordinary_iff_shortcut x).mpr
    (CollatzGoal.convergence_of_finalBound bound x hx)

-- 锁定量词次序和计量器归一化。
#check (fromBound :
  (∃ C : ℕ, ∀ H : ℕ, ∃ T ≥ H, ∃ L : ℕ,
    decide (GuardArmMeter.meter T L (T+2) ≤ C * 2^(T+1)) = true) →
  ∀ x : ℕ, 0 < x → ∃ t : ℕ, TriplePath.orbit x t = 1)
#print axioms fromBound

end MainRoute
