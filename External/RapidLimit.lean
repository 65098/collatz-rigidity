import RapidShort
namespace RapidLimit
open Finset Classical Filter Topology RapidScale RapidShort TimedClock CrossScale
noncomputable section
def bypass (M : ℕ) := (Ico M (2*M)).filter fun x =>
  ∀ t ≤ limit M, (bits M)^12 < run x t

theorem decay : Tendsto loss atTop (𝓝 0) := by
  let c : ℝ := 96490*3*1000000*16*20000000^5
  have t := tendsto_pow_const_mul_const_pow_of_lt_one 6
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have g := t.const_mul c
  rw [mul_zero] at g
  apply g.congr'
  filter_upwards with u
  unfold c loss pay weight factor
  push_cast
  rw [div_pow,one_pow]
  ring

theorem grow : Tendsto Nat.log2 atTop atTop := by
  apply tendsto_atTop.2
  intro i
  filter_upwards [eventually_ge_atTop (2^i)] with n h
  exact (Nat.le_log2 ((Nat.two_pow_pos i).trans_le h).ne').mpr h

theorem large : Tendsto bits atTop atTop := by
  apply tendsto_atTop_mono (f:=Nat.log2) _ grow
  intro n;unfold bits;omega

theorem huge : Tendsto (fun M => k (bits M)) atTop atTop := by
  apply tendsto_atTop.2
  intro i
  filter_upwards [(grow.comp large).eventually (eventually_ge_atTop (34*i))] with M h
  change 34*i ≤ (bits M).log2 at h
  unfold k;omega

theorem small : Tendsto (fun M => ((slow M).card:ℝ)/M) atTop (𝓝 0) := by
  have h : Tendsto (fun M => ((bits M:ℝ)+1)^4) atTop atTop := by
    apply tendsto_atTop_mono (f:=fun M => (bits M:ℝ)) _ (tendsto_natCast_atTop_atTop.comp large)
    intro M
    have u := Nat.cast_nonneg (α:=ℝ) (bits M)
    exact (show (bits M:ℝ) ≤ (bits M:ℝ)+1 by linarith).trans (le_self_pow₀ (by linarith) (by decide))
  have g : Tendsto (fun M => (4:ℝ)/((bits M:ℝ)+1)^4) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop h
  have f := g.add (decay.comp huge)
  rw [add_zero] at f
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds f
  · exact Eventually.of_forall fun M => by positivity
  filter_upwards [eventually_gt_atTop 0,large.eventually (eventually_ge_atTop (2^60)),
    huge.eventually (eventually_ge_atTop 90)] with M p a h
  exact RapidShort.bound p a h

theorem descent : Tendsto (fun M => ((bypass M).card:ℝ)/M) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds small
  · exact Eventually.of_forall fun M => by positivity
  filter_upwards with M
  have e : bypass M ⊆ slow M := by
    intro x f
    obtain ⟨r,u⟩ := mem_filter.mp f
    exact mem_filter.mpr ⟨r,fun i w => u i (by omega)⟩
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card e)) (Nat.cast_nonneg _)
#print axioms descent
end
end RapidLimit
