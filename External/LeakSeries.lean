import OrbitLeak
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace LeakSeries
open OrbitPower OrbitLeak Filter

noncomputable def term (h : ℕ) : ℝ := (shell (2^h) : ℝ) / 2^h

private noncomputable def fee (h : ℕ) : ℝ := 2 * term h + ((2:ℝ)⁻¹)^h
private noncomputable def tail (h : ℕ) : ℝ := ∑' i : ℕ, fee (i+h)

private theorem split (hs : Summable term) (h : ℕ) :
    tail h = fee h + tail (h+1) := by
  have he : Summable fee := (hs.mul_left 2).add
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  simpa only [tail, Nat.zero_add, Nat.add_assoc, Nat.add_comm 1] using
    ((summable_nat_add_iff h).mpr he).tsum_eq_zero_add

private theorem nn (h : ℕ) : 0 ≤ tail h := by
  apply tsum_nonneg
  intro i
  unfold fee term
  positivity

private theorem charge (hs : Summable term) (k d : ℕ) :
    (debt (2^k) d : ℝ) / (2^d*2^k) + tail (d+k+1) ≤ tail (k+1) := by
  induction d with
  | zero => simp [debt]
  | succ d ih =>
    apply le_trans _ ih
    rw [debt, Nat.succ_add, split hs (d+k+1)]
    push_cast
    have w : (born (2^(d+1)*2^k) : ℝ) ≤ 2*(shell (2^(d+1)*2^k) : ℝ)+1 := by
      exact_mod_cast born_le _
    apply le_trans (add_le_add (div_le_div_of_nonneg_right (add_le_add le_rfl w) (by positivity)) le_rfl)
    unfold fee term
    rw [inv_pow, Nat.succ_eq_add_one, show d+k+1=d+1+k by omega, pow_add (2:ℕ) (d+1) k, pow_add (2:ℝ) (d+1) k, pow_succ (2:ℝ) d]
    field_simp
    linarith

theorem uniformReal (hs : Summable term) {ε : ℝ} (pos : 0 < ε) :
    ∃ H, ∀ k ≥ H, ∀ d : ℕ, (debt (2^k) d : ℝ) / (2^d*2^k) < ε := by
  obtain ⟨H,h⟩ := eventually_atTop.1 ((tendsto_sum_nat_add fee).eventually
    (gt_mem_nhds pos))
  refine ⟨H,fun k hk d => ?_⟩
  exact lt_of_le_of_lt ((le_add_of_nonneg_right (nn _)).trans (charge hs k d))
    (h (k+1) (by omega))

private theorem scale {x n C : ℕ} (p : 0 < n)
    (e : (x:ℝ) / n < 1 / ((C:ℝ)+1)) : C*x<n := by
  have v := (div_lt_div_iff₀ (by positivity) (by positivity)).mp e
  have z : (C:ℝ)*x<n := by nlinarith [Nat.cast_nonneg (α := ℝ) x]
  exact_mod_cast z

theorem uniform (hs : Summable term) (C : ℕ) :
    ∃ H, ∀ k ≥ H, ∀ d : ℕ, C * debt (2^k) d < 2^d*2^k := by
  obtain ⟨H,h⟩ := uniformReal hs (by positivity : 0 < 1 / ((C:ℝ)+1))
  refine ⟨H,fun k hk d => scale (by positivity) ?_⟩
  push_cast
  exact h k hk d

theorem small (hs : Summable term) (C : ℕ) :
    ∃ H, ∀ k ≥ H, C*(shell (2^k)+1) < 2^k := by
  obtain ⟨H,h⟩ := eventually_atTop.1 ((tendsto_sum_nat_add fee).eventually
    (gt_mem_nhds (by positivity : 0 < 1 / ((C:ℝ)+1))))
  refine ⟨H,fun k hk => scale (by positivity) ?_⟩
  apply lt_of_le_of_lt _ (show tail k < _ from h k hk)
  rw [split hs k]
  apply le_trans _ (le_add_of_nonneg_right (nn _))
  unfold fee term
  push_cast
  rw [inv_pow]
  field_simp
  linarith [Nat.cast_nonneg (α := ℝ) (shell (2^k))]

theorem uniformMass (hs : Summable term) (C : ℕ) :
    ∃ H, ∀ k ≥ H, ∀ d : ℕ, C * mass (2^(k+d)) (2^d) < 2^(k+d) := by
  obtain ⟨H,h⟩ := uniform hs C
  refine ⟨H,fun k hk d => ?_⟩
  rw [Nat.add_comm k d, pow_add]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left C (carry _ _)) (h k hk d)

open Lean in
run_cmd do
  let env ← getEnv
  for n in #[`LeakSeries.uniformReal, `LeakSeries.uniform, `LeakSeries.small,
      `LeakSeries.uniformMass] do
    let some ci := env.find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    if n == `LeakSeries.uniformMass then
      unless ci.getUsedConstantsAsSet.contains `OrbitLeak.carry do
        throwError "Missing dependency OrbitLeak.carry for {n}"
    logInfo m!"Checked {n} {axs}"

end LeakSeries
