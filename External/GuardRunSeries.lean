-- Lean 4.30.0-rc2. Summable loss under arbitrary moving lists.
import GuardRunShell
import GuardRunLoss
import Mathlib.Analysis.SpecificLimits.Basic
namespace GuardRunSeries
open OrbitPower OrbitWindows GuardRunPack PrimitiveRoots

noncomputable def left (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (h : ℕ) :=
  tally (fun t => (2^h≤t ∧ Boundary t) ∧ Avoid (Nat.sqrt (h/128)) (M h) (Z h) t) (2*2^h)

theorem loss (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (h : ℕ) (room : M h≤2^(h/4)) :
    shell (2^h)≤2^(h/2)+left M Z h := by
  let r := Nat.sqrt (h/128)
  have a : r*r≤h/128 := Nat.sqrt_le _
  have f : h/128<(r+1)*(r+1) := Nat.lt_succ_sqrt _
  unfold shell left
  change _≤_+tally (fun t => _ ∧ Avoid r (M h) (Z h) t) _
  by_cases e : r=0
  · rw [e]
    apply Nat.le_trans (GuardRunLoss.charge _ 0 0 h (M h) 0 (Z h) (by simp [bits,GuardRunBoundary.limit]))
    simp only [pow_zero,one_mul]
    exact Nat.add_le_add (room.trans (Nat.pow_le_pow_right (by decide) (by omega : h/4≤h/2))) (Nat.le_refl _)
  exact GuardRunLoss.half _ _ (by omega) (by omega) (by omega) room

theorem geom (h : ℕ) : (2:ℝ)^(h/2)/(2:ℝ)^h≤(3/4:ℝ)^h := by
  rw [div_le_iff₀ (by positivity),← mul_pow]
  apply le_of_sq_le_sq _ (by positivity)
  rw [← pow_mul,pow_right_comm ((3/4:ℝ)*2)]
  exact (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by omega : h/2*2≤h)).trans
    (pow_le_pow_left₀ (by norm_num) (by norm_num) h)

theorem transfer (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (room : ∀ h, M h≤2^(h/4))
    (d : ¬Summable (fun h : ℕ => (shell (2^h) : ℝ)/2^h)) :
    ¬Summable (fun h : ℕ => (left M Z h : ℝ)/2^h) := by
  intro s
  apply d
  have g := summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤3/4) (by norm_num)
  apply Summable.of_nonneg_of_le (fun h => by positivity) _ (g.add s)
  intro h
  have u : (shell (2^h) : ℝ)≤2^(h/2)+(left M Z h : ℝ) := by
    exact_mod_cast loss M Z h (room h)
  apply le_trans (div_le_div_of_nonneg_right u (by positivity))
  rw [add_div]
  exact add_le_add (geom h) le_rfl

#print axioms transfer
end GuardRunSeries
