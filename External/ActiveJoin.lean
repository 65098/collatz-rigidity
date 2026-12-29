-- Optional joint audit. Requires 4.30.0-rc2 External caches from the coordinator.
import ActiveQuarter
import IslandPower
import GuardArmFilter
import IslandNineBand
namespace ActiveJoin
open GateTest IslandPower GuardRunStack

theorem paid {a b : ℕ} (l : 4*b<a) :
    Summable (IslandEscape.activeRate (threshold a b)) :=
  ActiveWalk.Sharp.shiftedPower l

theorem genuine {a b : ℕ} (l : 4*b<a) (bad : ∃ x, 0<x ∧ ¬Converges x)
    (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (room : ∀ h, M h≤2^(h/4)) :
    ¬Summable (rate (GuardArmJoint.Keep (threshold a b) M Z)) :=
  GuardArmRange.transfer _ (IslandJoint.wide bad M Z room _ (paid l)) GuardArmRange.tilt

theorem finite {a b : ℕ} (l : 4*b<a) (bad : ∃ x, 0<x ∧ ¬Converges x) (C H : ℕ) :
    ∃ h≥H, ∀ d : ℕ, C*2^h < h^2*IslandFinite.count (threshold a b h) h d :=
  IslandFinite.widePeaks bad _ (paid l) C H

-- No colour or non-convergence assumption. The central arm is not known
-- to avoid the outer arms for all times. Their arithmetic gaps alone survive.
theorem control {a b : ℕ} (l : 4*b<a) (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ)
    (room : ∀ h, M h≤2^(h/4)) :
    ¬Summable (rate (GuardArmFilter.Full (IslandNineBand.Q (threshold a b)) M Z)) :=
  GuardArmFilter.transfer _ (fun _ _ p => p.1) (IslandNineBand.deep _ (paid l)) M Z room
#print axioms paid
#print axioms genuine
#print axioms finite
#print axioms control
end ActiveJoin
