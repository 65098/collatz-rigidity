import Q2ExtraPort
import PeriodPropagation

/-! Conditional on the unit atom floor cited in Long (2.1).
No passage to an infinite-depth limit is used. -/
namespace PeriodFloor
open CrossScale PeriodMoment PeriodSpine Q1Retention StreamEdge Finset
noncomputable section

def Floor (c : ℝ) : Prop :=
  ∀ n y : ℕ, y%3 ≠ 0 → c ≤ rho n y

theorem advance {c b : ℝ} (f : Floor c) {x : ℕ} (a : x%2=1) {n : ℕ}
    (l : b ≤ c) (m : b ≤ v n x) : b ≤ v (n+1) (S x) := by
  have q : 2*T x = 3*x+1 := by unfold T; split <;> omega
  exact (Q2ExtraPort.floor a m (l.trans (f _ _ (by omega)))).trans (strip _ _).1

theorem propagate {c b : ℝ} (f : Floor c) {x : ℕ} (a : x%2=1) {n : ℕ}
    (l : b ≤ c) (m : b ≤ v n x) (i : ℕ) : b ≤ v (n+i) (S^[i] x) := by
  induction i with
  | zero => exact m
  | succ i ih =>
    rw [Function.iterate_succ_apply',← Nat.add_assoc]
    exact advance f (oddIter (by omega) a i) l ih

theorem triangle {c : ℝ} (f : Floor c) (p : 0<c) {x : ℕ} (a : x%2=1)
    (u : x%3≠0) {i n : ℕ} (l : i≤n) : c / x ≤ v n (S^[i] x) := by
  have m : c / x ≤ v (n-i) x :=
    div_le_div_of_nonneg_right (f _ _ u) (by positivity)
  have t := propagate f a (div_le_self p.le (by exact_mod_cast (show 1≤x by omega))) m i
  rwa [Nat.sub_add_cancel l] at t

theorem linear {c : ℝ} (f : Floor c) (p : 0<c) {x : ℕ} (a : x%2=1)
    (u : x%3≠0) (h : Function.Injective (run x)) {n : ℕ} (l : x≤n) :
    ¬ PeriodTail.small n (c/x) := by
  have z : 0<x := by omega
  let A := (range n).image (fun i => S^[i] x)
  have k : A.card = n := (card_image_of_injective _ (inj z h)).trans (card_range n)
  have r : A ⊆ period n := by
    intro y b
    obtain ⟨i,d,rfl⟩ := mem_image.mp b
    have e := mem_range.mp d
    by_cases w : i=0
    · rw [w,Function.iterate_zero_apply]
      apply mem_period.mpr
      have t : n < 2^n := Nat.lt_two_pow_self
      have b := Nat.pow_le_pow_left (show 2≤3 by decide) n
      exact ⟨z,by omega,a⟩
    exact PeriodPropagation.sub z a l (mem_image.mpr
      ⟨n-i,mem_range.mpr (by omega),by rw [Nat.sub_sub_self e.le]⟩)
  have b : (∑ _y ∈ A, c/x) ≤ ∑ y ∈ A, v n y := by
    apply sum_le_sum
    intro y d
    obtain ⟨i,t,rfl⟩ := mem_image.mp d
    exact triangle f p a u (mem_range.mp t).le
  rw [sum_const,nsmul_eq_mul,k,mul_comm] at b
  exact fun s => b.not_gt (s A r k.le)

#print axioms advance
#print axioms triangle
#print axioms linear
end
end PeriodFloor
