import FloorGoodDensity
namespace LeftLog
open Finset Filter FloorAtomTail CrossScale
theorem doubleMinimum (x : ℕ) : minimum (2*x) = minimum x := by
  have t : T (2*x) = x := by simp [T]
  have a : minimum x ≤ x := min_le x 0
  rw [EventualFloorFlow.step (2*x),t,min_eq_right (by omega)]
theorem sharp {C b : ℕ} (p : 0<C) (z : 0<b)
    (f : ∀ᶠ n : ℕ in atTop, ∃ A : Finset ℕ,
    (∀ x ∈ A, x%2=1 ∧ x<2^(11*(8*n+500)) ∧ minimum x=b) ∧
    (n:ℝ)/(8*(C:ℝ)*b) ≤ ∑ x ∈ A, 1/(x:ℝ)) :
    1/(704*(C:ℝ)*Real.log 2*b) ≤ EventualMinimum.mass b := by
  have l : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have u : 1/(8*(C:ℝ)*b*Real.log 2) ≤ 88 * EventualMinimum.mass b := by
    apply FloorGoodLimit.bound
    obtain ⟨K,h⟩ := eventually_atTop.mp f
    filter_upwards [eventually_ge_atTop (K+1),eventually_ge_atTop 101] with n t w
    obtain ⟨A,a,e⟩ := h (n-1) (by omega)
    let D := fun x : ℕ => 2*x
    refine ⟨A ∪ A.image D,?_,?_⟩
    · intro x hx
      rcases mem_union.mp hx with r|r
      · obtain ⟨i,s,v⟩ := a x r
        exact ⟨by omega,s.trans_le (Nat.pow_le_pow_right (by decide) (by omega)),v⟩
      obtain ⟨y,d,rfl⟩ := mem_image.mp r
      obtain ⟨i,s,v⟩ := a y d
      unfold D
      refine ⟨by omega,?_,(doubleMinimum y).trans v⟩
      have j := Nat.mul_lt_mul_of_pos_left s (by decide : 0<2)
      rw [←pow_succ'] at j
      exact j.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have d : Disjoint A (A.image D) := by
      apply disjoint_left.mpr
      intro x r q
      obtain ⟨y,_,rfl⟩ := mem_image.mp q
      have i := (a _ r).1
      unfold D at i
      omega
    rw [sum_union d,sum_image (show Set.InjOn D A by intro i _ j _ g;unfold D at g;omega)]
    have eq : (∑ x ∈ A, 1/(D x:ℝ)) = (1/2:ℝ)*∑ x ∈ A,1/(x:ℝ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      unfold D
      push_cast
      rw [one_div,mul_inv,one_div,one_div]
    rw [eq,←mul_div_assoc,mul_one]
    have q : (100:ℝ) ≤ ↑(n-1:ℕ) := by exact_mod_cast (show 100≤n-1 by omega)
    have j : (n:ℝ) = ↑(n-1:ℕ)+1 := by exact_mod_cast (show n=n-1+1 by omega)
    have r : (n:ℝ) ≤ 3/2 * (↑(n-1:ℕ):ℝ) * Real.log 2 := by
      nlinarith [Real.log_two_gt_d9]
    calc
      _ ≤ 3/2 * ((↑(n-1:ℕ):ℝ)/(8*C*b)) := by
        rw [div_le_iff₀ (by positivity)]
        convert r using 1
        field_simp
      _ ≤ _ := by linarith only [e]
  rw [div_le_iff₀ (by positivity)] at u ⊢
  linarith only [u]
theorem lower : ∃ C : ℕ, 0<C ∧ ∀ b : ℕ, good b →
    1/(704*(C:ℝ)*Real.log 2*b) ≤ EventualMinimum.mass b := by
  obtain ⟨C,p,f⟩ := FloorGoodForest.forest
  exact ⟨C,p,fun b g => sharp p (by have := g.1;omega) (f b g)⟩
#print axioms doubleMinimum
#print axioms sharp
#print axioms lower
end LeftLog
