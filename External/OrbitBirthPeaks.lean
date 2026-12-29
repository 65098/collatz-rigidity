-- Lean 4.30.0-rc2 only. Arbitrarily large factors, shell indices may differ.
import OrbitBirthSeries
import Mathlib.Analysis.PSeries

namespace OrbitBirthPeaks
open OrbitBirthSeries OrbitLeak OrbitBirth GateTest
theorem escape {f : ℕ → ℕ} (e : ¬Summable (rate f))
    {g : ℕ → ℝ} (s : Summable g) (H : ℕ) :
    ∃ h≥H, g h < rate f h := by
  by_contra! no
  apply e
  apply (summable_nat_add_iff H).mp
  exact Summable.of_nonneg_of_le (fun i => by unfold rate;positivity)
    (fun i => no _ (by omega)) ((summable_nat_add_iff H).mpr s)

theorem almost {f : ℕ → ℕ} (e : ¬Summable (rate f))
    (C H : ℕ) : ∃ h≥H, C*2^h<h^2*f (2^h) := by
  have s := (Real.summable_one_div_nat_pow.mpr (by decide : 1<(2:ℕ))).mul_left (C:ℝ)
  obtain ⟨h,l,t⟩ := escape e s (H+1)
  change (C:ℝ)*(1/(h:ℝ)^2)<(f (2^h):ℝ)/2^h at t
  have p : 0<h := by omega
  rw [← mul_div_assoc,mul_one,div_lt_div_iff₀ (by positivity) (by positivity),
    mul_comm (f (2^h):ℝ)] at t
  exact ⟨h,by omega,by exact_mod_cast t⟩

theorem peaks (bad : ∃ x, 0<x ∧ ¬Converges x) (C H : ℕ) :
    (∃ h≥H, C*2^h<h^2*born (2^h)) ∧
    (∃ h≥H, C*2^h<h^2*down (2^h)) ∧
    (∃ h≥H, C*2^h<h^2*islands (2^h)) :=
  ⟨almost (up bad) C H, almost (OrbitBirthSeries.death bad) C H,
    almost (isolated bad) C H⟩
#print axioms peaks
end OrbitBirthPeaks
