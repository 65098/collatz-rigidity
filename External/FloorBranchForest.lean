import FloorPrefixForest

/-! First-entry forests avoiding one prescribed final odd predecessor. -/
namespace FloorBranchForest
open Finset Filter FloorGoodMass Q1Retention UnitBudget FloorAtomTail

theorem parent : ∃ C I : ℕ, ∀ z p : ℕ, z%2=1 → z%3 ≠ 0 →
    ∃ y : ℕ, y%2=1 ∧ (z+4)*2^500 < y ∧ y ≤ C*z ∧ S y=z ∧ y≠p ∧
      ∀ i ≥ I, 1/4 ≤ UnitWord.G 500 i y := by
  obtain ⟨C,I,w⟩ := FloorPrefixForest.parent
  refine ⟨C*(C+1),I,?_⟩
  intro z p o u
  have l : 1≤z := by omega
  obtain ⟨y,a,t,r,v,g⟩ := w z z l o u le_rfl
  by_cases e : y=p
  · have d := Nat.le_mul_of_pos_left z (Nat.succ_pos C)
    obtain ⟨b,q,s,h,f,m⟩ := w ((C+1)*z) z (l.trans d) o u d
    refine ⟨b,q,(Nat.mul_le_mul_right _ (Nat.add_le_add_right d _)).trans_lt s,
      by rwa [mul_assoc],f,?_,m⟩
    have j : (C+1)*z+4 ≤ ((C+1)*z+4)*2^500 := Nat.le_mul_of_pos_right ((C+1)*z+4) (by positivity)
    have j' : (C+1)*z+4 < b := lt_of_le_of_lt j s
    rw [Nat.succ_mul] at j'
    omega
  exact ⟨y,a,t,r.trans (Nat.mul_le_mul_right z
    (Nat.le_mul_of_pos_right C (Nat.succ_pos C))),v,e,g⟩

theorem forest : ∃ C : ℕ, 0<C ∧ ∀ z p : ℕ, z%2=1 → z%3 ≠ 0 →
    ∀ᶠ n : ℕ in atTop, ∃ A : Finset ℕ, (∀ x ∈ A, x%2=1 ∧ x<2^(11*(8*n+500)) ∧
      (∃ k, S^[k+1] x=z ∧ S^[k] x ≠ p ∧ ∀ i≤k, z<S^[i] x) ∧ minimum x=minimum z) ∧
      (n:ℝ)/(8*(C:ℝ)*z) ≤ ∑ x ∈ A, 1/(x:ℝ) := by
  obtain ⟨C,I,w⟩ := parent
  refine ⟨C+1,by omega,?_⟩
  intro z p oz uz
  obtain ⟨y,o,f,r,v,ne,h⟩ := w z p oz uz
  filter_upwards [eventually_ge_atTop I,eventually_ge_atTop y] with n u zn
  let m := 8*n+500
  let J := Ico n (2*n)
  refine ⟨J.biUnion (fun i => sources y i m),?_,?_⟩
  · intro x hx
    obtain ⟨i,_,a⟩ := mem_biUnion.mp hx
    obtain ⟨_,_,_,p,q,_⟩ := mem.mp a
    have e := (FloorGoodForest.first o f v a).1
    have d : ∀ j<depth i+1, z<S^[j] x := fun j l => above o f a j (by omega)
    exact ⟨q,p,⟨depth i,e,by rw [arrive o a]; exact ne,above o f a⟩,
      FloorPrefixForest.minimum_eq q le_rfl e d⟩
  rw [sum_biUnion (FloorGoodForest.disjoint_sources o f v J m)]
  have d : (8:ℝ)*y ≤ 8*((C+1:ℕ):ℝ)*z := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact_mod_cast (r.trans (Nat.mul_le_mul_right z (Nat.le_succ C)))
  apply le_trans (b:=∑ _i ∈ J, (1:ℝ)/(8*y))
  · rw [sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one,show J.card=n by
      unfold J; rw [Nat.card_Ico]; omega]
    have p : 0<y := by omega
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) d
  apply sum_le_sum
  intro i hi
  obtain ⟨l,q⟩ := mem_Ico.mp hi
  exact mass o ((zn.trans l).trans_lt Nat.lt_two_pow_self)
    (by unfold m; omega) (h i (u.trans l))

#print axioms parent
#print axioms forest
end FloorBranchForest
