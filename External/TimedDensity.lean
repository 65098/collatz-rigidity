import GridOdd
import Erdos1135.ND.PositiveDensity.ExplicitSeedToCount
import Erdos1135.ND.PositiveDensity.ExplicitUnitSupportedFrozenSeed

namespace TimedDensity
open Erdos1135 Erdos1135.ND.PositiveDensity
noncomputable section

def fast := rawCollatzLogTimeOneSet (523/50)

set_option maxHeartbeats 1200000 in
theorem positive : ∃ δ : ℝ, 0<δ ∧ ∃ L : ℕ, ∀ Y ≥ L,
    δ*Y ≤ (Terras.natCount fast Y : ℝ) := by
  let b : ℕ := 2^80
  let C := explicitSyracuseMixingCoefficient
  let N := explicitLogarithmicSeedGeneration b C
  let M := explicitOnePeriodSeedRootBound b N
  let A := explicitLogarithmicGoodMarkedStart b C N
  let m := 132*M*C+1
  let J := A + 2*m + 20*10^9
  let H := ndExplicitRootIntervalHeight b 17 M J
  have mix : Tao.syracFineScaleMixingAt 6 (C:ℝ) := explicitSyracuseMixing_six
  have pm : 1 ≤ m := Nat.le_add_left _ _
  have s := exists_onePeriod_bounded_successful_full_core_mark (b:=b) le_rfl N
  have seed := exists_bounded_logarithmic_uniform_twoThirds_seed_of_mark
    (b:=b) le_rfl C mix (N:=N) le_rfl M s
  have sq : 88*(M:ℝ)*(C:ℝ) ≤ (2/3:ℝ)*(m:ℝ)^2 := by
    have h : (m:ℝ) = 132*(M:ℝ)*C+1 := by unfold m;push_cast;ring
    nlinarith only [h,sq_nonneg ((m:ℝ)-1)]
  have pos : 0<M := explicitOnePeriodSeedRootBound_pos .. 
  have room : ∀ U : NDGeom2ShiftedWideSymmetricRootSideUniformFloorState,
      U.floor = b → ∀ n, J ≤ n →
        m ≤ (U.forwardIterate (fun j => 16+j/100) n).floor/4 := by
    intro U _ n hn
    exact (U.explicitConductor_quarter_room _ _ _ (by unfold J at hn;omega)).1
  have bound := explicit_count_ten46_from_supplied_margin_and_reference_height
    (b:=b) le_rfl M A (2/3) (by norm_num) seed pm C (Nat.cast_nonneg C)
    (explicitMixing_quadratic (Nat.cast_nonneg C) mix pm) sq (3^m) (by positivity)
    (unitReferenceDensity_finite_upper m) J (by unfold J;omega) (by unfold J;omega)
    room H (by
      intro U hu hroot i
      have cap (n : ℕ) : 16+n/100 ≤ 17*(n+1) := by omega
      have t := U.iterate_physicalIntervalMax_le_explicit _ 17 M cap hroot J i
      rw [hu] at t
      exact t)
  exact ⟨_,by positivity,_,bound⟩
#print axioms positive
end
end TimedDensity
