import FuseFamily
namespace FuseSchedule
open Finset Classical Filter Topology FuseFamily
noncomputable section

def grid (r : ℕ) : Tags := range r ×ˢ range r

def allowed (k r : ℕ) := (r:ℝ)*rate (grid r) k ≤ 1

def width (k : ℕ) := Nat.findGreatest (allowed k) k

def tags (k : ℕ) := grid (width k)

theorem valid (k : ℕ) : (width k:ℝ)*rate (tags k) k ≤ 1 := by
  have u : allowed k 0 := by simp [allowed]
  exact Nat.findGreatest_spec (Nat.zero_le k) u

theorem grow : Tendsto width atTop atTop := by
  refine tendsto_atTop.2 (fun r => ?_)
  have e : Tendsto (fun k => (r:ℝ)*rate (grid r) k) atTop (𝓝 0) := by
    simpa using (decay (grid r)).const_mul (r:ℝ)
  filter_upwards [eventually_ge_atTop r,e.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))]
    with k a b
  exact Nat.le_findGreatest a (show allowed k r from b.le)

theorem vanishes : Tendsto (fun k => rate (tags k) k) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun b h => Eventually.of_forall fun k => h.trans_le (nonneg _ _),?_⟩
  intro b h
  obtain ⟨r,p⟩ := exists_nat_gt (1/b)
  filter_upwards [grow.eventually (eventually_ge_atTop r)] with k a
  have y : 1 < (width k:ℝ)*b :=
    (div_lt_iff₀ h).mp (p.trans_le (by exact_mod_cast a))
  exact lt_of_mul_lt_mul_left ((valid k).trans_lt y) (by positivity)

theorem covers (h c : ℕ) : ∀ᶠ k in atTop, (h,c) ∈ tags k := by
  filter_upwards [grow.eventually (eventually_ge_atTop (h+c+1))] with k a
  exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
#print axioms vanishes
end
end FuseSchedule
