import StripCode
namespace RightStart
open StripExtensions StripPrice StripCode IslandRestart Real Finset Classical
theorem pos {D i g x X : ℕ} (q : Start D i g x X) : 0<g := by
  by_contra! v
  apply q.2.1 i le_rfl
  unfold Hit
  rw [q.2.2,show g=0 by omega,Nat.add_zero]
  exact q.1.1

theorem subprice {D i g x X : ℕ} (q : Start D i g x X)
    {P : Finset ℕ} (sub : P ⊆ passes D i g x X) {F : ℕ → Finset ℕ}
    (f : ∀ t∈P, F t ⊆ range (16*g))
    (w : ∀ t∈P, ∀ j∈F t, ∀ u∈P, t%2^j=u%2^j → t%2^(j+1)=u%2^(j+1)) :
    (∑ t∈P, ((2:ℝ)^(F t).card-1))/2^(16*g) ≤
      4/exp (g/2048:ℝ) + (((passes D i g x X) \ P).card:ℝ)/2^(16*g) := by
  have v : ∑ t∈P, (2:ℝ)^(F t).card ≤ 2^(16*g) := by
    have hp : P ⊆ range (2^(16*g)) := sub.trans (Finset.filter_subset _ _)
    exact_mod_cast (PathBudget.bound hp f w)
  have h : ((((passes D i g x X) \ P).card:ℝ) + P.card) = (passes D i g x X).card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card sub
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,div_le_iff₀ (by positivity),
    add_mul,div_mul_cancel₀ _ (by positivity)]
  have r := (le_div_iff₀ (by positivity)).mp (dense (pos q) q)
  linarith
#print axioms pos
#print axioms subprice
end RightStart
