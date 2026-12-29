import ScaleCover
namespace ScalePeak
open Finset Classical CrossScale NetGraph NetBad NetFinite NetCharge ScaleAtom Filter Topology
open SyracuseSmooth
noncomputable section
variable {M m k : ℕ} {A : Finset ℕ}
def rate (M : ℕ) := (peak M:ℝ)/M
def factor (m : ℕ) : ℝ := 2*3^m*threshold m
def loss (m : ℕ) : ℝ := 8*err m + StreamCost.tail m

theorem incoming (u : legal (2*M) A) :
    value A ≤ StreamPush.amount ((ScaleAtom.top M A).image (fun x => 2*x)) := by
  rw [boundary u]
  apply (sub_le_self _ (sum_nonneg fun x _ => StreamPush.nonneg x)).trans
  apply StreamPush.mono
  intro x v
  obtain ⟨a,b⟩ := mem_filter.mp v
  have y := (inverse x A).mp a
  have l := mem_range.mp (u.1 y)
  have g : 2*T x = x ∧ M ≤ T x := by unfold T at l ⊢;split at l <;> split <;> omega
  exact mem_image.mpr ⟨T x,mem_inter.mpr ⟨y,mem_Ico.mpr ⟨g.2,l⟩⟩,g.1⟩

theorem localBound (u : legal (2*M) A) (p : 1≤m) (v : 2^(4*m+5) ≤ M) :
    value A ≤ 2*3^m*((ScaleAtom.top M A).card:ℝ)/M + 8*err m := by
  have z : (ScaleAtom.top M A).image (fun x => 2*x) ⊆ RapidWeights.targets (4*M) := by
    intro x a
    obtain ⟨y,b,rfl⟩ := mem_image.mp a
    obtain ⟨l,r⟩ := mem_Ico.mp (mem_inter.mp b).2
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  apply ((incoming u).trans (StreamWindow.target p (v.trans (by omega)) z)).trans
  rw [card_image_of_injective _ (by intro i j w;dsimp at w;omega)]
  push_cast
  exact le_of_eq (by ring)

theorem estimate (p : 1≤m) (v : 2^(4*m+5) ≤ M) :
    F ≤ factor m * rate M + loss m := by
  have w : threshold m ≤ 2*M :=
    Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide) (by omega)).trans v)
  obtain ⟨B,b,c,h⟩ := ScaleCover.captured p w
  have z : ((ScaleAtom.top M B).card:ℝ) ≤ threshold m*(peak M:ℝ) := by exact_mod_cast c
  apply (h.trans (add_le_add (localBound b p v) le_rfl)).trans
  unfold factor rate loss
  rw [add_assoc]
  apply add_le_add _ le_rfl
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_assoc (2*3^m)]
  exact mul_le_mul_of_nonneg_left z (by positivity)

theorem decay : Tendsto loss atTop (𝓝 0) := by
  have f : Tendsto err atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    ((tendsto_pow_atTop (by decide : (6:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
  simpa only [mul_zero,add_zero] using (f.const_mul 8).add StreamCost.decay

theorem forced (e : ∃ x, E x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ M in atTop, δ ≤ rate M := by
  have y := NetBad.positive e
  obtain ⟨m,p,r⟩ := ((eventually_ge_atTop 1).and (decay.eventually_lt_const (half_pos y))).exists
  have g : 0 < factor m := by unfold factor threshold;positivity
  refine ⟨F/2/factor m,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2^(4*m+5))] with M v
  rw [div_le_iff₀ g]
  linarith only [estimate p v,r]
#print axioms forced
end
end ScalePeak
