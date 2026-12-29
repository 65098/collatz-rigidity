-- Lean 4.30.0-rc2. The target lists may vary from shell to shell.
import StripLandingCell
namespace StripLandingWindow
open StripLandingCell StripBillRange SummitResidue PrimitiveRoots CrossScale Clock24
open Finset Classical
noncomputable section

def shared (L A K : ℕ) (S Z : Finset ℕ) :=
  ∀ x∈S, ∃ z∈Z, fixed L A K z x

theorem shell {w L j H r : ℕ} (l : StripLandingCell.floor w≤L) (p : 1≤w)
    (e : H^2+w≤j+1) (u : H^2+r≤j)
    {A K : ℕ} {S Z : Finset ℕ} (s : shared L A K S Z)
    (f : ∀ x∈S, 2^j≤x ∧ x<2^(j+1) ∧ ActiveExit.splitExit r x) :
    (2:ℝ)^w*(∑ x∈S, (x:ℝ)⁻¹) ≤
      4*Z.card*((tally (Bad (H^2)) (2^(H^2)):ℝ)/2^(H^2)) := by
  have b := batch l p A K e S Z (fun x a => ⟨(f x a).1,(f x a).2.1,
    ActiveExit.badWord ((Nat.pow_le_pow_right (by decide : 0<2) u).trans (f x a).1)
      (f x a).2.2,s x a⟩)
  have m : (S.card:ℝ)≤(Z.card:ℝ)*(2*(2^(j+1-w-H^2)*(tally (Bad (H^2)) (2^(H^2)):ℝ))) := by
    exact_mod_cast b
  have t : (2:ℝ)^(j+1-w-H^2)*2^w*2^(H^2)=2^j*2 := by
    rw [← pow_add,← pow_add,show j+1-w-H^2+w+H^2=j+1 by omega,pow_succ]
  apply (mul_le_mul_of_nonneg_left
    (sum_le_card_nsmul _ _ ((2:ℝ)^j)⁻¹ (fun x a => ?_)) (by positivity : 0≤(2:ℝ)^w)).trans
  · rw [nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right m (by positivity))
      (by positivity : 0≤(2:ℝ)^w)).trans
    apply le_of_eq
    rw [← div_eq_mul_inv,← mul_div_assoc,← mul_div_assoc]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination 2*(Z.card:ℝ)*(tally (Bad (H^2)) (2^(H^2)):ℝ)*t
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (f x a).1)

theorem bound : ∃ C : ℝ, 0≤C ∧ ∀ {w L H r A K : ℕ} {S Z : ℕ → Finset ℕ},
    StripLandingCell.floor w≤L → 1≤w → 1≤H → inside S r H →
    ∀ J : Finset ℕ, (∀ j∈J, H^2+w≤j+1 ∧ shared L A K (S j) (Z j)) →
    (H:ℝ)*2^w*(∑ j∈J, ∑ x∈S j, (x:ℝ)⁻¹) ≤ C*∑ j∈J, ((Z j).card:ℝ) := by
  obtain ⟨C,c,g⟩ := ActiveWalk.allBad
  refine ⟨4*C,by positivity,?_⟩
  intro w L H r A K S Z l p a u J v
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro j d
  by_cases b : (S j).Nonempty
  · obtain ⟨x,m⟩ := b
    have e := shell l p (v j d).1 (u.2 j x m).1 (v j d).2
      (fun y h => ⟨(u.2 j y h).2.1,mem_range.mp (u.1 _ h),(u.2 j y h).2.2⟩)
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left e (by positivity : 0≤(H:ℝ))).trans
    have z := mul_le_mul_of_nonneg_left (g H a) (by positivity : 0≤4*((Z j).card:ℝ))
    linarith only [z]
  rw [not_nonempty_iff_eq_empty.mp b,sum_empty,mul_zero];positivity

#print axioms shell
#print axioms bound
end
end StripLandingWindow
