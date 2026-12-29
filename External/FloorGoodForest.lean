import FloorGoodMass
import FloorGoodParent
import FloorAtomTail
import ShellTargetFirst

/-! Disjoint first visits from high odd sources to a fixed permanent minimum. -/
namespace FloorGoodForest
open Finset Filter CrossScale Clock24 FloorGoodMass Q1Retention UnitBudget FloorAtomTail
variable {b x y i m : ℕ}

theorem first (o : y%2=1) (t : (b+4)*2^500 < y) (v : S y=b)
    (a : x ∈ sources y i m) : ShellTargetFirst.first b x (depth i+1) := by
  refine ⟨by rw [Function.iterate_succ_apply',arrive o a,v],?_⟩
  intro j l
  exact (above o t a j (by omega)).ne'

theorem minimum_eq (g : good b) (o : y%2=1) (t : (b+4)*2^500 < y) (v : S y=b)
    (a : x ∈ sources y i m) : minimum x=b := by
  obtain ⟨_,_,_,_,r,_⟩ := mem.mp a
  have p := (first o t v a).1
  obtain ⟨d,_,e⟩ := reach x (by omega) (depth i+1)
  apply le_antisymm ((min_le x d).trans (e.trans p).le)
  have u (j : ℕ) : b ≤ S^[j] x := by
    by_cases w : j≤depth i
    · exact (above o t a j w).le
    obtain ⟨k,l⟩ := Nat.exists_eq_add_of_le (show depth i+1≤j by omega)
    rw [l,Nat.add_comm,Function.iterate_add_apply,p]
    obtain ⟨z,_,h⟩ := reach b (by have := g.1; omega) k
    exact (g.2.2 z).trans h.le
  suffices ∀ j, b ≤ run x j from this _
  intro j
  apply le_trans _ (PeriodSpine.strip 0 _).2
  rw [Q3ShellOdd.project,od x r]
  exact u _

theorem disjoint_sources (o : y%2=1) (t : (b+4)*2^500 < y) (v : S y=b)
    (J : Finset ℕ) (m : ℕ) : (J : Set ℕ).PairwiseDisjoint (fun i => sources y i m) := by
  intro i _ j _ ne
  apply disjoint_left.mpr
  intro z a c
  have e := ShellTargetFirst.unique (first o t v a) (first o t v c)
  unfold depth k at e
  omega

theorem forest : ∃ C : ℕ, 0<C ∧ ∀ b : ℕ, good b → ∀ᶠ n : ℕ in atTop,
    ∃ A : Finset ℕ, (∀ x ∈ A, x%2=1 ∧ x<2^(11*(8*n+500)) ∧ minimum x=b) ∧
      (n:ℝ)/(8*(C:ℝ)*b) ≤ ∑ x ∈ A, 1/(x:ℝ) := by
  obtain ⟨C,I,w⟩ := FloorGoodParent.parent
  refine ⟨C+1,by omega,?_⟩
  intro b g
  obtain ⟨y,o,t,r,v,h⟩ := w b g.1 g.2.1
  filter_upwards [eventually_ge_atTop I,eventually_ge_atTop y] with n u z
  let m := 8*n+500
  let J := Ico n (2*n)
  refine ⟨J.biUnion (fun i => sources y i m),?_,?_⟩
  · intro x hx
    obtain ⟨i,_,a⟩ := mem_biUnion.mp hx
    obtain ⟨_,_,_,p,q,_⟩ := mem.mp a
    exact ⟨q,p,minimum_eq g o t v a⟩
  rw [sum_biUnion (disjoint_sources o t v J m)]
  have d : (8:ℝ)*y ≤ 8*((C+1:ℕ):ℝ)*b := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact_mod_cast (r.trans (Nat.mul_le_mul_right b (Nat.le_succ C)))
  apply le_trans (b:=∑ _i ∈ J, (1:ℝ)/(8*y))
  · rw [sum_const,nsmul_eq_mul,←mul_div_assoc,mul_one,show J.card=n by
      unfold J; rw [Nat.card_Ico]; omega]
    have p : 0<y := by omega
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) d
  apply sum_le_sum
  intro i hi
  obtain ⟨l,q⟩ := mem_Ico.mp hi
  exact mass o ((z.trans l).trans_lt Nat.lt_two_pow_self)
    (by unfold m; omega) (h i (u.trans l))

#print axioms first
#print axioms minimum_eq
#print axioms disjoint_sources
#print axioms forest
end FloorGoodForest
