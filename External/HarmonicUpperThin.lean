import HarmonicUpperLoss
import HarmonicThin

/-! Arbitrary heights are allowed. Outside the standard odd period,
the numerator ceiling and the denominator alone give exponential decay. -/
namespace HarmonicUpper
open Finset Filter Topology Q1Retention CrossScale PeriodMoment
noncomputable section

theorem repeats (g : ∀ x, 0<x → GateTest.Converges x) : RecordWindow.repeats := by
  intro x p h
  obtain ⟨i,t⟩ := g x p
  have a : run x (i+2) = run x i := by
    rw [Clock24.shifted,t]
    decide
  have := h a
  omega

theorem inside (g : ∀ x, 0<x → GateTest.Converges x) :
    ∀ e : ℝ, 0<e → ∀ᶠ n in atTop, PeriodTail.small n e := by
  apply PeriodBudget.sufficient (d:=id)
  intro e p
  filter_upwards [RecordWindow.small_iff.mpr (repeats g) (e/2) (half_pos p),
    eventually_ge_atTop 1] with n h l
  have a : (1:ℝ) ≤ n := by exact_mod_cast l
  simp only [id_eq]
  linarith only [h,mul_le_mul_of_nonneg_left a p.le]

theorem outside {n y : ℕ} (o : y%2=1) (h : y ∉ period n) :
    v n y ≤ (2/3:ℝ)^n := by
  rw [mem_period] at h
  have p : (3:ℝ)^n ≤ y := by exact_mod_cast (show 3^n ≤ y by omega)
  rw [v,div_pow]
  exact div_le_div₀ (by positivity) (PeriodAtom.bound n y) (by positivity) p

theorem endpoint (g : ∀ x, 0<x → GateTest.Converges x) {e : ℝ} (p : 0<e) :
    ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℕ, (∀ y ∈ A, y%2=1) → A.card ≤ n →
      (∑ y ∈ A, v n y) < e*n := by
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)
  filter_upwards [inside g _ (half_pos p),
    t.eventually (gt_mem_nhds (half_pos p))] with n a b A o k
  have l := a (A ∩ period n) inter_subset_right ((card_le_card inter_subset_left).trans k)
  have r : (∑ y ∈ A \ (A ∩ period n), v n y) ≤ e/2*n := by
    rw [show A \ (A ∩ period n) = A \ period n by ext; simp]
    refine le_trans (b:=∑ _y ∈ A \ period n, e/2) ?_ ?_
    · apply sum_le_sum
      intro y hy
      obtain ⟨s,u⟩ := mem_sdiff.mp hy
      exact (outside (o y s) u).trans b.le
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      ((card_le_card sdiff_subset).trans k)) (half_pos p).le
  rw [←sum_sdiff (show A ∩ period n ⊆ A from inter_subset_left)]
  linarith only [l,r]

theorem stronger (g : ∀ x, 0<x → GateTest.Converges x) {e : ℝ} (p : 0<e) :
    ∀ᶠ n : ℕ in atTop, ∀ B : Finset ℕ, (∀ b ∈ B, b%2=1) →
      1 ∉ B.image (S^[n]) → (B.image (S^[n])).card ≤ n →
      (∑ b ∈ B, (1:ℝ)/b) < e*n := by
  filter_upwards [endpoint g (half_pos p),sublinear g (half_pos p)] with n a h B o u k
  exact (bound o n).trans_lt (by linarith only [a _ (fun _ hz => odd o n hz) k,h B o u])

theorem small (g : ∀ x, 0<x → GateTest.Converges x) {e : ℝ} (p : 0<e) :
    ∀ᶠ n : ℕ in atTop, ∀ B : Finset ℕ, (∀ b ∈ B, b%2=1) →
      1 ∉ B.image (S^[n]) → (B.image (S^[n])).card ≤ n →
      (∑ b ∈ B, (1:ℝ)/b) < e*((n:ℝ)+1) := by
  filter_upwards [stronger g p] with n a B o u k
  exact (a B o u k).trans (by linarith only [p])

theorem thin (g : ∀ x, 0<x → GateTest.Converges x) : HarmonicThin.Thin := by
  intro e p
  filter_upwards [stronger g p] with n a B o u k
  exact (a B (fun b hb => (o b hb).1) u k).le

#print axioms endpoint
#print axioms stronger
#print axioms small
#print axioms thin
end
end HarmonicUpper
