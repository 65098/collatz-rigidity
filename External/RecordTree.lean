import UnitBudgetLayer
import Q3FiniteTree

/-! Exhaustion of weighted Syracuse predecessor rows by finite trees. -/
namespace RecordTree
open Finset PeriodMoment Q1Retention UnitBudgetLayer CrossScale StreamEdge Filter Topology
noncomputable section

def pred (y j : ℕ) := (2^(j+1)*y-1)/3

theorem parent {y j : ℕ} (o : y%2=1) (a : 2^(j+1)*y%3=1) :
    pred y j % 2 = 1 ∧ S (pred y j) = y ∧ 2^(j+1)*y=3*pred y j+1 := by
  have eq : 2^(j+1)*y=3*pred y j+1 := by unfold pred; omega
  rw [pow_succ',mul_assoc] at eq
  have b : pred y j%2=1 := by omega
  have t : T (pred y j) = 2^j*y := by unfold T; split <;> omega
  refine ⟨b,?_,by rw [pow_succ',mul_assoc,eq]⟩
  rw [S,t]
  clear eq t a b
  induction j with
  | zero => simpa using od y o
  | succ j ih => rw [pow_succ',mul_assoc,ev,ih]

theorem convertTerm {y j : ℕ} (o : y%2=1) (a : 2^(j+1)*y%3=1) (n : ℕ) :
    term n y (j+1) / y = w (pred y j) * v n (pred y j) := by
  obtain ⟨p,_,eq⟩ := parent o a
  have e : (2:ℝ)^(j+1)*y=3*pred y j+1 := by exact_mod_cast eq
  have u : 0 < (pred y j:ℝ) := by exact_mod_cast (show 0<pred y j by omega)
  have t : 0 < (y:ℝ) := by exact_mod_cast (show 0<y by omega)
  rw [term,if_pos a]
  change 3/(2:ℝ)^(j+1)*rho n (pred y j)/y = _
  rw [w,v]
  field_simp
  linear_combination -3 * (pred y j:ℝ) * rho n (pred y j) * e

theorem layer {y n : ℕ} {C : ℝ} (o : y%2=1)
    (u : ∀ B : Finset ℕ, (∀ b ∈ B, b%2=1 ∧ S b = y) →
      (∑ b ∈ B, w b * v n b) ≤ C) : v (n+1) y ≤ C := by
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have r := ((t.const_mul ((2:ℝ)^(n+1))).div_const (y:ℝ)).const_add C
  rw [mul_zero,zero_div,add_zero] at r
  apply ge_of_tendsto r
  filter_upwards with L
  let E := (range L).filter fun j => 2^(j+1)*y%3=1
  have inj : Set.InjOn (pred y) E := by
    intro j hj k hk e
    have q := (parent o (mem_filter.mp (show j ∈ E from hj)).2).2.2
    rw [e,←(parent o (mem_filter.mp (show k ∈ E from hk)).2).2.2] at q
    exact Nat.succ.inj (Nat.pow_right_injective (by decide : 1<2)
      (Nat.eq_of_mul_eq_mul_right (by omega : 0<y) q))
  have b := u (E.image (pred y)) (by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨p,s,_⟩ := parent o (mem_filter.mp hj).2
    exact ⟨p,s⟩)
  rw [sum_image inj] at b
  rw [v,← truncated n y L,add_div]
  apply add_le_add
  · apply le_trans _ b
    rw [sum_div]
    have z : ∑ j ∈ range L, term n y (j+1) / y =
        ∑ j ∈ E, term n y (j+1) / y := by
      unfold E
      rw [sum_filter]
      apply sum_congr rfl
      intro j _
      by_cases a : 2^(j+1)*y%3=1 <;> simp [term,a]
    rw [z]
    exact le_of_eq (sum_congr rfl fun j hj => convertTerm o (mem_filter.mp hj).2 n)
  · simp only [div_pow,one_pow,←mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (PeriodAtom.bound ..)
      (by positivity)) (by positivity)

theorem collect {A : Finset ℕ} {n : ℕ} {g : ℕ → ℝ} {C : ℝ}
    (o : ∀ y ∈ A, y%2=1) (p : ∀ y ∈ A, 0 ≤ g y)
    (u : ∀ B : Finset ℕ, (∀ b ∈ B, b%2=1 ∧ S b ∈ A) →
      (∑ b ∈ B, (g (S b)*w b) * v n b) ≤ C) :
    (∑ y ∈ A, g y * v (n+1) y) ≤ C := by
  induction A using Finset.induction_on generalizing C with
  | empty => simpa using u ∅ (by simp)
  | @insert y A hy ih =>
    rw [sum_insert hy,add_comm,← le_sub_iff_add_le]
    apply ih (fun i hi => o i (mem_insert_of_mem hi)) (fun i hi => p i (mem_insert_of_mem hi))
    intro B hB
    rw [le_sub_iff_add_le,add_comm,←le_sub_iff_add_le]
    have single (D : Finset ℕ) (hd : ∀ d ∈ D, d%2=1 ∧ S d=y) :
        g y * (∑ d ∈ D, w d * v n d) ≤ C - ∑ b ∈ B, (g (S b)*w b) * v n b := by
      have dis : Disjoint D B := by
        apply disjoint_left.mpr
        intro d ad bd
        exact hy ((hd d ad).2 ▸ (hB d bd).2)
      have r := u (D ∪ B) (by
        intro d h
        rcases mem_union.mp h with a|a
        · exact ⟨(hd d a).1, mem_insert.mpr (.inl (hd d a).2)⟩
        · exact ⟨(hB d a).1, mem_insert_of_mem (hB d a).2⟩)
      rw [sum_union dis] at r
      rw [le_sub_iff_add_le,mul_sum]
      apply le_trans _ r
      apply add_le_add_left
      exact le_of_eq (sum_congr rfl fun d ad => by rw [(hd d ad).2,mul_assoc])
    rcases (p y (mem_insert_self ..)).eq_or_lt with e|e
    · rw [←e,zero_mul]
      simpa using single ∅ (by simp)
    rw [mul_comm,← le_div_iff₀ e]
    apply layer (o y (mem_insert_self ..))
    intro D hd
    rw [le_div_iff₀ e,mul_comm]
    exact single D hd

theorem weighted {n : ℕ} {A : Finset ℕ} {g : ℕ → ℝ} {C : ℝ}
    (o : ∀ y ∈ A, y%2=1) (p : ∀ y ∈ A, 0 ≤ g y)
    (u : ∀ B : Finset ℕ, (∀ b ∈ B, b%2=1 ∧ S^[n] b ∈ A) →
      (∑ b ∈ B, g (S^[n] b) * (weight b n / (b:ℝ))) ≤ C) :
    (∑ y ∈ A, g y * v n y) ≤ C := by
  induction n generalizing A g with
  | zero =>
    simpa [v,weight,PeriodPath.init] using u A (fun b hb => ⟨o b hb,hb⟩)
  | succ n ih =>
    apply collect o p
    intro B hB
    apply ih (fun b hb => (hB b hb).1)
    · intro b hb
      exact mul_nonneg (p _ (hB b hb).2) ((Real.exp_pos _).le.trans
        (low_one b (by have := (hB b hb).1; omega)))
    intro D hd
    apply le_trans _ (u D (by
      intro b hb
      rw [Function.iterate_succ_apply']
      exact ⟨(hd b hb).1,(hB _ (hd b hb).2).2⟩))
    apply le_of_eq
    apply sum_congr rfl
    intro b _
    rw [Function.iterate_succ_apply',weight,weight,prod_range_succ]
    ring

theorem bound {n : ℕ} {A : Finset ℕ} {C : ℝ} (o : ∀ y ∈ A, y%2=1)
    (u : ∀ B : Finset ℕ, (∀ b ∈ B, b%2=1 ∧ S^[n] b ∈ A) →
      (∑ b ∈ B, weight b n / (b:ℝ)) ≤ C) :
    (∑ y ∈ A, v n y) ≤ C := by
  simpa only [one_mul] using weighted (n:=n) (g:=fun _ => 1) (C:=C) o
    (fun _ _ => zero_le_one) (by simpa only [one_mul] using u)

#print axioms weighted
#print axioms bound
#print axioms layer
end
end RecordTree
