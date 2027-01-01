import StripCentralFiber
namespace RightFiber
open StripCentralFiber Finset

theorem cost {H A z t P K m : ℕ} {S : Finset ℕ} (h : 0<z) (g : Fixed H A z t P K S)
    (c : S.card≤2^m) (l : 2*A≤t) :
    (∑ x∈S,(1:ℝ)/x) ≤ 2^(1+m)*(3/4:ℝ)^A/z := by
  have a := mass h g
  have b : (S.card:ℝ) ≤ 2^m := by exact_mod_cast c
  have d : (2:ℝ)^(2*A) * z * (∑ x∈S,(1:ℝ)/x) ≤ (2:ℝ)^m*(2*3^A) :=
    le_trans (by gcongr; norm_num) (a.trans (by gcongr))
  rw [pow_mul,show (2:ℝ)^2=4 by norm_num] at d
  rw [div_pow,pow_add]
  field_simp
  linarith only [d]

theorem neighboring {H A z t P K : ℕ} {S : Finset ℕ} (h : 0<z) (g : Fixed H A z t P K S)
    (c : S.Nonempty) : ∃ j, ∀ x∈S, 2^j≤x ∧ x<2^(j+2) := by
  let y := S.min' c
  have m := (g.1 _ (min'_mem S c)).2.2.1
  have d : 0<y := by
    by_contra! b
    change 2^t*z≤2*(3^A*y) at m
    rw [show y=0 by omega,mul_zero,mul_zero] at m
    exact (by positivity : 0<2^t*z).not_ge m
  refine ⟨y.log2,fun x v => ⟨(Nat.log2_self_le d.ne').trans (min'_le S x v),?_⟩⟩
  have a : x ≤ 2*y := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^A)
    rw [mul_left_comm]
    exact (g.1 x v).2.2.2.trans m
  rw [pow_succ']
  exact a.trans_lt (Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (by decide))
#print axioms cost
#print axioms neighboring
end RightFiber
