import HarmonicLowerRow

/-! Accumulation over distinct predecessor levels and a common later clock. -/
namespace HarmonicLower
open Finset Q1Retention UnitUniform CrossScale Filter Topology
noncomputable section

def forest (z m : ℕ) := (Icc 1 m).biUnion (parents z m)

theorem separated {z : ℕ} (p : ∀ k : ℕ, 0<k → S^[k] z ≠ z)
    {x j k : ℕ} (a : S^[j] x = z) (b : S^[k] x = z) : j=k := by
  have c {i t : ℕ} (h : i<t) (u : S^[i] x=z) (v : S^[t] x=z) : False := by
    apply p (t-i) (by omega)
    rw [←u,←Function.iterate_add_apply,Nat.sub_add_cancel h.le,v,u]
  rcases lt_trichotomy j k with h|h|h
  · exact False.elim (c h a b)
  · exact h
  · exact False.elim (c h b a)

theorem forest_mass {z m : ℕ} (o : z%2=1) (u : ¬ 3 ∣ z)
    (p : ∀ k : ℕ, 0<k → S^[k] z ≠ z)
    (a : z < 2^m) (b : (1/2:ℝ)^m ≤ eta/2) :
    (m:ℝ)*eta/(2*z) ≤ ∑ x ∈ forest z m, 1/(x:ℝ) := by
  have d : Set.PairwiseDisjoint (↑(Icc 1 m) : Set ℕ) (parents z m) := by
    intro j _ k _ ne
    apply disjoint_left.mpr
    intro x hj hk
    exact ne (separated p (mem_filter.mp hj).2.2 (mem_filter.mp hk).2.2)
  rw [forest,sum_biUnion d]
  have w := sum_le_sum (s:=Icc 1 m)
    (fun j hj => row o u a b (mem_Icc.mp hj).2)
  rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,←mul_div_assoc] at w
  exact w

theorem members {z m x : ℕ} (hx : x ∈ forest z m) : x%2=1 ∧ x<2^(11*m) := by
  obtain ⟨j,_,t⟩ := mem_biUnion.mp hx
  exact ⟨(mem_filter.mp t).2.1,mem_range.mp (mem_filter.mp t).1⟩

theorem subset (z : ℕ) {m n : ℕ} (h : m ≤ n) :
    (forest z m).image (S^[n]) ⊆ (Icc 1 m).image (fun j => S^[n-j] z) := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨j,hj,t⟩ := mem_biUnion.mp hx
  have a : S^[j] x=z := (mem_filter.mp t).2.2
  refine mem_image.mpr ⟨j,hj,?_⟩
  rw [←a,←Function.iterate_add_apply,Nat.sub_add_cancel ((mem_Icc.mp hj).2.trans h)]

theorem card (z : ℕ) {m n : ℕ} (h : m ≤ n) :
    ((forest z m).image (S^[n])).card ≤ m := by
  have u := (card_le_card (subset z h)).trans card_image_le
  rwa [Nat.card_Icc,Nat.add_sub_cancel] at u

theorem eventually_mass {z : ℕ} (o : z%2=1) (u : ¬ 3 ∣ z)
    (p : ∀ k : ℕ, 0<k → S^[k] z ≠ z) :
    ∀ᶠ m : ℕ in atTop, (m:ℝ)*eta/(2*z) ≤ ∑ x ∈ forest z m, 1/(x:ℝ) := by
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  filter_upwards [eventually_ge_atTop z,t.eventually (gt_mem_nhds (half_pos eta_pos))]
    with m hm e
  exact forest_mass o u p (hm.trans_lt Nat.lt_two_pow_self) (le_of_lt e)

theorem escape {z : ℕ} (o : z%2=1) (u : ¬ 3 ∣ z)
    (d : ∀ j : ℕ, S^[j] z ≠ 1) (h : ∀ j : ℕ, 0<j → S^[j] z ≠ z) :
    ∀ᶠ m : ℕ in atTop, ∀ n ≥ 11*m, ∃ A : Finset ℕ,
      (∀ b ∈ A, b%2=1 ∧ b<2^(11*m)) ∧
      (m:ℝ)*eta/(2*(z:ℝ)) ≤ (∑ b ∈ A, 1/(b:ℝ)) ∧
      (A.image (S^[n])).card ≤ m ∧ 1 ∉ A.image (S^[n]) := by
  filter_upwards [eventually_mass o u h] with m hm
  intro n hn
  have l : m ≤ n := by omega
  refine ⟨forest z m,fun _ hx => members hx,hm,card z l,?_⟩
  intro e
  obtain ⟨j,_,q⟩ := mem_image.mp (subset z l e)
  exact d _ q

#print axioms escape
#print axioms forest_mass
#print axioms eventually_mass
#print axioms card
end
end HarmonicLower
