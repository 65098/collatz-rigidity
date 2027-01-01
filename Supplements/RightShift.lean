import UniformDrift

namespace RightShift
open UniformBarrier Finset Filter

-- The reverse one-step estimate complements UniformBarrier.move.
theorem back (P : ℕ → Prop) (h u : ℕ) :
    window P h u ≤ window P h 0 + u / (2:ℝ)^h := by
  unfold window
  rw [←add_div,div_le_div_iff_of_pos_right (by positivity)]
  induction u with
  | zero => simp
  | succ u ih =>
    have a := sum_range_succ (fun i => flag P (2^h+i+u)) (2^h)
    rw [sum_range_succ' _ (2^h)] at a
    have b : 0 ≤ flag P (2^h+0+u) := by unfold flag; split <;> norm_num
    have c : flag P (2^h+2^h+u) ≤ 1 := by unfold flag; split <;> norm_num
    simp only [Nat.add_succ,Nat.succ_add] at a
    rw [Nat.cast_succ]
    simp only [Nat.add_succ]
    linarith

theorem distance (N u : ℕ) : |charge N u - charge N 0| ≤ 2*(u:ℝ) := by
  have g : (∑ h ∈ range N, (u:ℝ)/2^h) ≤ 2*(u:ℝ) := by
    simp_rw [div_eq_mul_inv,←inv_pow]
    rw [←mul_sum,mul_comm 2]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have q := hasSum_geometric_of_lt_one (r:=(2:ℝ)⁻¹) (by norm_num) (by norm_num)
    apply le_trans (q.summable.sum_le_tsum (range N) (fun i _ => by positivity))
    rw [q.tsum_eq]
    norm_num
  unfold charge
  rw [←sum_sub_distrib]
  apply le_trans (abs_sum_le_sum_abs ..)
  apply le_trans _ g
  refine sum_le_sum fun h _ => abs_le.mpr ?_
  constructor
  · linarith only [UniformBarrier.move (residue (depth h)) h u]
  · linarith only [back (residue (depth h)) h u]

theorem unshifted :
    (∃ C : ℝ, ∃ B : ℕ, ∀ N, ∃ u ≤ B, charge N u ≤ C) ↔
    (∃ C : ℝ, ∀ N, charge N 0 ≤ C) := by
  constructor
  · rintro ⟨C,B,h⟩
    refine ⟨C+2*B,fun N => ?_⟩
    obtain ⟨u,b,q⟩ := h N
    have s : (u:ℝ) ≤ B := by exact_mod_cast b
    linarith only [q,s,(abs_le.mp (distance N u)).1]
  · rintro ⟨C,h⟩
    exact ⟨C,0,fun N => ⟨0,le_rfl,h N⟩⟩

theorem sameCap (C : ℝ) (B : ℕ) :
    (∀ N, ∃ u ≤ B, charge N u ≤ C) ↔ ∃ u ≤ B, ∀ N, charge N u ≤ C := by
  constructor
  · intro good
    by_contra! fail
    have e : ∀ᶠ N : ℕ in atTop, ∀ u∈range (B+1), C < charge N u := by
      apply (eventually_all_finset _).mpr
      intro u hu
      obtain ⟨m,w⟩ := fail u (Nat.le_of_lt_succ (mem_range.mp hu))
      filter_upwards [eventually_ge_atTop m] with N hN
      apply w.trans_le
      unfold charge
      apply sum_le_sum_of_subset_of_nonneg (range_mono hN)
      intro i _ _
      unfold window
      exact div_nonneg (sum_nonneg (fun _ _ => by unfold flag; split <;> norm_num)) (by positivity)
    obtain ⟨N,h⟩ := e.exists
    obtain ⟨u,b,v⟩ := good N
    exact (h u (mem_range.mpr (Nat.lt_succ_of_le b))).not_ge v
  · rintro ⟨u,b,v⟩ N
    exact ⟨u,b,v N⟩

#print axioms distance
#print axioms unshifted
#print axioms sameCap
end RightShift
