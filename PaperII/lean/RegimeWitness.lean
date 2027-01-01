import AssemblyJoint
import TransferHigh
namespace Assembly
open RankAudit Q2Audit Filter Topology
theorem witness : Tall (fun d => 2^(d^2)) (fun _ => 0) ∧ Wide (fun _ => 0) := by
  refine ⟨⟨Eventually.of_forall fun _ => Nat.zero_le _,?_,?_⟩,?_⟩
  · filter_upwards [eventually_gt_atTop 0] with d hd
    exact one_lt_pow₀ (by decide) (by positivity)
  · have a := (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).div_const (Real.log 2)
    rw [zero_div] at a
    apply a.congr'
    filter_upwards [eventually_gt_atTop 0] with d hd
    simp only [Function.comp_apply,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    field_simp
  · simpa [Wide] using (tendsto_id : Tendsto (fun d : ℕ => d) atTop atTop)

theorem coreLimit {Y b : ℕ → ℕ} (h : Tall Y b) (c : Conclusions Y b) :
    Tendsto (fun d => (highWindow Y b d).err (fun y => (highWindow Y b d).c y-2/3))
      atTop (𝓝 0) := by
  have up := h.rankCore.add c.2.2.1
  rw [zero_add] at up
  refine squeeze_zero (fun _ => Window.err_nonneg _ _) (fun d => ?_) up
  dsimp only
  unfold Window.err
  rw [← Window.cost_add]
  apply Window.cost_mono
  intro y _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Window.n_nonneg _ _)
  rw [abs_sub_comm ((highWindow Y b d).r y)]
  exact abs_sub_le _ _ _
#print axioms witness
#print axioms coreLimit
