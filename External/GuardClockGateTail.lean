-- Lean 4.30.0-rc2
import GuardClockGates
namespace GuardClockGateTail
open GuardClockGates GuardArmStrip Filter GateTest GuardRunStack WordCover Classical
noncomputable section
theorem growth (bad : ∃ x, 0<x ∧ ¬Converges x) (B D F : ℕ → ℕ)
    (g : Tendsto B atTop atTop) (f : Tendsto F atTop atTop) (C : ℝ) (k : ℕ) :
    ∀ᶠ T in atTop, ∀ L, ∀ S : Finset ℕ, S.card≤k → C<scan B D S T L (F T) := by
  obtain ⟨H,a⟩ := GuardClockGates.persistent bad B D g C k
  filter_upwards [a,f.eventually (eventually_ge_atTop H)] with T v l
  intro L S b
  exact (v L S b).trans_le (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono l) (fun _ _ _ => by unfold rate;positivity))

theorem low (bad : ∃ x, 0<x ∧ ¬Converges x) (B D : ℕ → ℕ)
    (g : Tendsto B atTop atTop) (C : ℝ) (k : ℕ) :
    ∀ᶠ T in atTop, ∀ L, ∀ S : Finset ℕ, S.card≤k → C<scan B D S T L ((5*T+11)/12) := by
  apply growth bad B D _ g _ C k
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop (12*n)] with i j
  omega
#print axioms low
end
end GuardClockGateTail
