import CapSafeClock

/-! One pair of clocks supports many residue classes simultaneously
for every modulus up to the ternary precision. -/
namespace CapSafe
open Finset UnitWord UnitTail UnitBudgetWords CapSix
open StreamEdge (rho)
noncomputable section
open scoped Classical

def residues (n V y e d s M : ℕ) : Finset ℕ :=
  ((cube (n+2) V).filter fun w =>
    legal y w ∧ w.sum=e+d+s ∧ ∃ v, w=e::d::v).image (fun w => endpoint y w % M)

theorem price {n M : ℕ} (t : 4 ≤ n) (p : 0<M) (u : M ≤ 3^(n/8))
    (E : Finset ℕ)
    (b : (E.card:ℝ)*(80*2^500*(9*n+1)) ≤ M) :
    error n M E ≤ 1/8 := by
  have r : (0:ℝ) < M := by exact_mod_cast p
  have v : (M:ℝ) ≤ 3^(n/8) := by exact_mod_cast u
  have h := div_le_div_of_nonneg_left (by positivity : (0:ℝ) ≤ 2^500) r v
  have g : (1/2:ℝ)^n ≤ 1/16 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num : (1/2:ℝ) ≤ 1) t).trans (by norm_num)
  unfold error
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl h) (Nat.cast_nonneg E.card))
      (by positivity : (0:ℝ) ≤ 9*n+1)) g)
  generalize (2:ℝ)^500=C at b ⊢
  field_simp
  linarith only [b]

theorem many :
    ∃ B m : ℕ, ∀ n ≥ m, ∀ V : ℕ, B*(n+1)^2 ≤ 2^V →
      ∀ y : ℕ, y%2=1 → ¬3∣y → ∀ x : ℕ,
        ∃ e d s : ℕ, valid y e ∧ root y e ≠ x ∧ 1 ≤ d ∧ d ≤ 2*3^m ∧
          n ≤ s ∧ s ≤ 10*n ∧ ∀ M : ℕ, 0<M → M ≤ 3^(n/8) →
            M < (residues n V y e d s M).card * (80*2^500*(9*(n:ℝ)+1)) := by
  obtain ⟨c,p,B,m,h⟩ := common
  refine ⟨B,max m 4,?_⟩
  intro n l V w y o u x
  obtain ⟨e,d,s,b,a,k,q,H,L,g⟩ := h n (by omega) V w y o u x
  refine ⟨e,d,s,b,a,k,q.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<3)
    (le_max_left ..))),H,L,?_⟩
  intro M t v
  by_contra! f
  obtain ⟨A,⟨r,z⟩,j,T⟩ := g M t _ (price (by omega : 4≤n) t v _ f)
  have emp : A = ∅ := by
    apply eq_empty_of_forall_notMem
    intro w hw
    obtain ⟨i,o,d⟩ := z w hw
    exact d (mem_image.mpr ⟨w,mem_filter.mpr ⟨r hw,o,j w hw,i⟩,rfl⟩)
  rw [emp,op,sum_empty] at T
  exact (by positivity : (0:ℝ)<c/(9*n+1)).not_ge T

#print axioms many
end
end CapSafe

