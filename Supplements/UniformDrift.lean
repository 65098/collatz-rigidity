import UniformWindow
namespace UniformBarrier
open Finset OrbitWindows
noncomputable section
theorem move (P : ℕ → Prop) (h u : ℕ) :
    window P h 0 ≤ window P h u + u / (2:ℝ)^h := by
  unfold window
  rw [←add_div,div_le_div_iff_of_pos_right (by positivity)]
  induction u with
  | zero => simp
  | succ u ih =>
    have a := sum_range_succ (fun i => flag P (2^h+i+u)) (2^h)
    rw [sum_range_succ' _ (2^h)] at a
    have b : flag P (2^h+0+u) ≤ 1 := by unfold flag; split <;> norm_num
    have c : 0 ≤ flag P (2^h+2^h+u) := by unfold flag; split <;> norm_num
    simp only [Nat.add_succ,Nat.succ_add] at a
    rw [Nat.cast_succ]
    simp only [Nat.add_succ]
    linarith

theorem transfer (N u : ℕ) :
    ∑ h ∈ range N, LeakSeries.term h ≤ charge N u + 2*(u:ℝ) := by
  have g : (∑ h ∈ range N, (u:ℝ)/2^h) ≤ 2*(u:ℝ) := by
    simp_rw [div_eq_mul_inv,←inv_pow]
    rw [←mul_sum,mul_comm 2]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have q := hasSum_geometric_of_lt_one (r:=(2:ℝ)⁻¹) (by norm_num) (by norm_num)
    apply le_trans (q.summable.sum_le_tsum (range N) (fun i _ => by positivity))
    rw [q.tsum_eq]
    norm_num
  apply le_trans _ (add_le_add_right g _)
  unfold charge
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro h _
  rw [atZero]
  exact (move Boundary h u).trans (add_le_add_left (dominates _ _ _) _)

theorem confined (C : ℝ) (B : ℕ)
    (good : ∀ N : ℕ, ∃ u ≤ B, charge N u ≤ C) : CollatzGoal.FinalBound := by
  rw [← CollatzGoal.criterion,TurnSeries.criterion]
  apply summable_of_sum_range_le (c:=C+2*B) (fun h => by unfold LeakSeries.term;positivity)
  intro N
  obtain ⟨u,b,p⟩ := good N
  apply (transfer N u).trans
  gcongr
end
end UniformBarrier
namespace UniformBarrier
open Finset OrbitWindows
noncomputable section
def mass (n : ℕ) := ∑ h ∈ range n, LeakSeries.term h
def band (P : ℕ → ℕ → Prop) (K n u : ℕ) :=
  ∑ j ∈ range n, window (P (K+j)) (K+j) u

theorem bandTransfer (P : ℕ → ℕ → Prop) (cover : ∀ h x, Boundary x → P h x) (K n u : ℕ) :
    mass (K+n) ≤ mass K + band P K n u + 2*(u:ℝ)/2^K := by
  have g : (∑ j ∈ range n, (u:ℝ)/2^(K+j)) ≤ 2*(u:ℝ)/2^K := by
    simp_rw [pow_add,←div_div]
    have q := hasSum_geometric_of_lt_one (r:=(2:ℝ)⁻¹) (by norm_num) (by norm_num)
    simp_rw [div_eq_mul_inv,←inv_pow]
    rw [←mul_sum,mul_comm 2,mul_right_comm (u:ℝ) 2]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans (q.summable.sum_le_tsum (range n) (fun i _ => by positivity))
    rw [q.tsum_eq]
    norm_num
  apply le_trans _ (add_le_add_right g _)
  unfold mass band
  rw [sum_range_add,add_assoc,←sum_add_distrib]
  apply add_le_add_right
  apply sum_le_sum
  intro h _
  rw [atZero]
  apply (move Boundary _ u).trans
  apply add_le_add_left
  unfold window
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro i _
  by_cases p : Boundary (2^(K+h)+i+u)
  · simp [flag,p,cover (K+h) _ p]
  simp [flag,p]
  split <;> norm_num
end
end UniformBarrier
#print axioms UniformBarrier.move
#print axioms UniformBarrier.transfer
#print axioms UniformBarrier.confined
#print axioms UniformBarrier.bandTransfer
