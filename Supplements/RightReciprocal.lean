import StripLowFiber
namespace RightReciprocal
open StripLowFiber Finset
noncomputable section

def bill (Z : ℕ → ℕ → Finset ℕ) (k x H : ℕ) :=
  ∑ j∈(range H).filter (k<·),
    ∑ y∈(book Z k x j).filter (fun y => 2^j ≤ y), (y:ℝ)⁻¹

theorem one (Z : ℕ → ℕ → Finset ℕ) (k x H : ℕ) (b : ∀ j n, (Z j n).card≤2^n) :
    bill Z k x H ≤ (1/((k:ℝ)+1)^2)/2^k := by
  apply le_trans _ (div_le_div_of_nonneg_right (total Z k x b H) (by positivity))
  unfold bill
  rw [sum_div]
  apply sum_le_sum
  intro j hj
  have l := (mem_filter.mp hj).2
  rw [div_div, ←pow_add,Nat.sub_add_cancel l.le]
  have h : (∑ _∈book Z k x j, (1:ℝ)/2^j)=((book Z k x j).card:ℝ)/2^j := by rw [sum_const,nsmul_eq_mul,mul_one_div]
  apply le_trans _ h.le
  apply le_trans (sum_le_sum (g:=fun _ => (1:ℝ)/2^j) ?_)
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  intro y hy
  rw [←one_div]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (mem_filter.mp hy).2)

theorem allPrefixes (Z : ℕ → ℕ → ℕ → Finset ℕ) (k H : ℕ) (b : ∀ x j n, (Z x j n).card≤2^n) :
    ∑ x∈range (2^(k+1)), bill (Z x) k x H ≤ 2/((k:ℝ)+1)^2 := by
  apply le_trans (sum_le_sum (fun x _ => one (Z x) k x H (b x)))
  rw [sum_const,card_range,nsmul_eq_mul]
  push_cast
  rw [pow_succ]
  field_simp; exact le_rfl

#print axioms one
#print axioms allPrefixes
end
end RightReciprocal
