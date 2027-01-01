import FloorTopLaw
namespace PairObstruction
open Finset FloorTopLaw FloorBitsPrefix Filter Topology
noncomputable section

def model (h : ℕ) := (Ico (2^h) (2^(h+1))).filter (fun x => x%2=0)

theorem atIndex {h d i t : ℕ} (l : d<h) (b : i<2^d) (r : t<2^(h-d)) :
    value (model h) h d i t = if t%2=0 then 1 else 0 := by
  have e : 2^d*2^(h-d)=(2:ℕ)^h := by rw [←pow_add,Nat.add_sub_of_le l.le]
  have v := Nat.mul_le_mul_right (2^(h-d)) b
  change (i+1)*_ ≤ _ at v
  rw [Nat.add_mul,one_mul,e] at v
  have k : 2 ∣ (2:ℕ)^(h-d) := dvd_pow_self _ (by omega)
  have u := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right k (2^d+i))
  have m : (2^d+i)*2^(h-d)+t ∈ Ico (2^h) (2^(h+1)) := by
    rw [mem_Ico,Nat.add_mul,e,pow_succ]; omega
  unfold value bit model
  simp only [mem_filter,m,true_and]
  rw [Nat.add_mod,u,zero_add,Nat.mod_mod]

theorem half (n : ℕ) :
    (∑ t ∈ range (2*n), (if t%2=0 then (1:ℝ) else 0)) = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih]
    simp

theorem avgHalf {h d i : ℕ} (l : d<h) (b : i<2^d) :
    avg (model h) h d i = 1/2 := by
  unfold FloorTopLaw.avg
  rw [sum_congr rfl (fun t r => atIndex l b (mem_range.mp r))]
  obtain ⟨n,p⟩ : 2 ∣ (2:ℕ)^(h-d) := dvd_pow_self _ (by omega)
  rw [p,half]
  have z : (2:ℝ)^(h-d)=2*n := by exact_mod_cast p
  field_simp
  linarith

theorem separate :
    (∀ d i : ℕ, i<2^d → Tendsto (fun h => avg (model h) h d i) atTop (𝓝 (1/2))) ∧
    ¬ Law model 1 (1/2) := by
  constructor
  · intro d i b
    exact tendsto_const_nhds.congr' ((eventually_gt_atTop d).mono fun _ l => (avgHalf l b).symm)
  intro w
  have g : Tendsto (fun h => pair (model h) h 1 0 1) atTop (𝓝 (1/2)) := by
    apply (w.1 0 (by decide)).congr'
    filter_upwards [eventually_gt_atTop 1] with h l
    unfold FloorTopLaw.avg pair
    congr 1
    apply sum_congr rfl
    intro t r
    rw [atIndex l (by decide : 0<2^1) (mem_range.mp r),
        atIndex l (by decide : 1<2^1) (mem_range.mp r)]
    split <;> simp
  have := tendsto_nhds_unique g (w.2 0 (by decide) 1 (by decide) (by decide))
  norm_num at this
#print axioms atIndex
#print axioms half
#print axioms avgHalf
#print axioms separate
end
end PairObstruction
