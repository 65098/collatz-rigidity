import UnitWordMix
import UnitBudgetPrice

/-! A single summable allowance pays for smoothing and one discarded tail. -/
namespace UnitWord
open UnitBudget UnitBudgetPrice SyracuseSmooth
noncomputable section

def flat (B : ℕ) : ℝ := ((B:ℝ)+3) * (5 * (2:ℝ)^B)
def charge (B : ℕ) : ℝ := flat B * (C + 2)

theorem flat_pos (B : ℕ) : 0 < flat B := by unfold flat; positivity

theorem fee_le {j i : ℕ} (a : j ≤ i) (B : ℕ) :
    fee B j ≤ flat B * ((i:ℝ)+1) := by
  unfold fee flat
  rw [mul_right_comm ((B:ℝ)+3)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have u : (j:ℝ) ≤ i := by exact_mod_cast a
  linarith only [u,show (0:ℝ)≤B*i by positivity]

theorem charge_le (B i : ℕ) :
    fee B i * err (k i) + fee B (i-k i) * (2*(999/1000:ℝ)^(k i+1)) ≤
      price (charge B) i := by
  let a := 1 / (k i:ℝ)^6
  let b := (999/1000:ℝ)^(k i)
  have h : 0 ≤ C := by unfold C; positivity
  have u : 0 ≤ a := by unfold a; positivity
  have v : 0 ≤ b := by unfold b; positivity
  have e : err (k i) = C * a := by unfold err a; ring
  rw [e,pow_succ]
  apply le_trans (add_le_add
    (mul_le_mul_of_nonneg_right (fee_le (le_refl i) B) (mul_nonneg h u))
    (mul_le_mul_of_nonneg_right (fee_le (Nat.sub_le i (k i)) B) (by positivity)))
  rw [←mul_add]
  have z : C*a + 2*(b*(999/1000)) ≤ (C+2)*(a+b) := by
    linarith only [mul_nonneg h v,u,v]
  apply le_trans (mul_le_mul_of_nonneg_left z (mul_nonneg (flat_pos B).le (by positivity)))
  unfold price charge a b
  exact le_of_eq (by ring)

theorem mix_le (B i : ℕ) : fee B i * err (k i) ≤ price (charge B) i :=
  (le_add_of_nonneg_right (mul_nonneg (fee_pos ..).le (by positivity))).trans (charge_le B i)

#print axioms charge_le
#print axioms mix_le
end
end UnitWord
