import StreamMix
namespace StreamCost
open Finset Classical StreamEdge StreamMix SyracuseSmooth Filter Topology
noncomputable section
variable {x k : ℕ} {S : Finset ℕ}

def price (k : ℕ) : ℝ := 256*err k + 432*(3/16:ℝ)^k
def delta (x : ℕ) : ℝ := mass x - edge x

theorem charge (p : 0<x) (l : band x=k) :
    delta x ≤ (|rho (depth x) x - rho k x| + |rho (index x) x - rho k x| +
      3^(k+3)/2^(4*k)) / 2^(4*k) := by
  have a : (2:ℝ)^(4*k) ≤ x := by exact_mod_cast (bounds p l).1
  have t : (0:ℝ)<x := by positivity
  have f : rho (index x) x ≤ (3:ℝ)^(k+3) :=
    (ceiling _ _).trans (pow_le_pow_right₀ (by norm_num) (mem_Icc.mp (address p l)).2)
  have d : rho (index x) x / ((x:ℝ)+1) ≤ 3^(k+3)/(2:ℝ)^(4*k) :=
    (div_le_div_of_nonneg_right f (by positivity : (0:ℝ)≤x+1)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
  apply le_trans _ (div_le_div_of_nonneg_left (by positivity) (by positivity) a)
  unfold delta mass edge
  rw [le_div_iff₀ t,sub_mul,div_mul_cancel₀ _ t.ne']
  have e := div_mul_cancel₀ (rho (index x) x) (by positivity : (x:ℝ)+1≠0)
  linarith only [d,e, le_abs_self (rho (depth x) x-rho k x),
    neg_le_abs (rho (index x) x-rho k x)]

theorem row (p : 1 ≤ k) (g : ∀ x ∈ S, 0<x ∧ band x=k) :
    ∑ x ∈ S, delta x ≤ price k := by
  have q := variation p g depth (fun x m => mem_Icc.mpr (by rw [depth,(g x m).2];omega))
  have r := variation p g index (fun x m => address (g x m).1 (g x m).2)
  have v : (S.card:ℝ) ≤ (2:ℝ)^(4*k+4) := by
    have z : S ⊆ range (2^(4*k+4)) := fun x m => mem_range.mpr (bounds (g x m).1 (g x m).2).2
    exact_mod_cast (card_le_card z).trans (card_range _).le
  apply (sum_le_sum (fun x m => charge (g x m).1 (g x m).2)).trans
  rw [←sum_div,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul]
  apply (div_le_div_of_nonneg_right (add_le_add (add_le_add q r)
    (mul_le_mul_of_nonneg_right v (by positivity))) (by positivity)).trans
  unfold price
  rw [pow_add,pow_add (3:ℝ),pow_mul,div_pow]
  norm_num
  exact le_of_eq (by field_simp;ring)

theorem paid : Summable price := by
  have a := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 6)).mul_left C
  have b := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/16) (by norm_num)
  unfold price err
  simpa only [price,err,←mul_div_assoc,mul_one] using (a.mul_left 256).add (b.mul_left 432)

def tail (k : ℕ) := ∑' i : ℕ, price (i+k)

theorem decay : Tendsto tail atTop (𝓝 0) := tendsto_sum_nat_add price

theorem budget (p : 1 ≤ k) (h : ∀ x ∈ S, 2^(4*k) ≤ x) : ∑ x ∈ S, delta x ≤ tail k := by
  let f := fun x => band x - k
  let B := S.image f
  have l (x) (a : x ∈ S) : 0<x ∧ k ≤ band x := by
    have y := (Nat.two_pow_pos _).trans_le (h x a)
    have := (Nat.le_log2 y.ne').mpr (h x a)
    exact ⟨y,by unfold band;omega⟩
  rw [←sum_fiberwise_of_maps_to (g:=f) (t:=B) (fun x a => mem_image_of_mem f a)]
  apply le_trans _ (((summable_nat_add_iff k).mpr paid).sum_le_tsum B
    (fun _ _ => by unfold price err C;positivity))
  apply sum_le_sum
  intro i _
  apply row (by omega)
  intro x a
  obtain ⟨m,g⟩ := mem_filter.mp a
  obtain ⟨v,u⟩ := l x m
  exact ⟨v,by unfold f at g;omega⟩
#print axioms budget
end
end StreamCost
