import Q3Products
import Mathlib.Data.Nat.Factorization.Basic
namespace Q3Column
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]
def Private (q : I → ℕ) : Prop :=
  (∀ i, q i ≠ 0) ∧ ∀ i, ∃ p : ℕ, p.Prime ∧ ¬ p ∣ 3 ∧ p ∣ q i ∧ ∀ j, j ≠ i → ¬ p ∣ q j

omit [DecidableEq I] in
theorem sep {q : I → ℕ} (H : Private q) : Separated q := by
  intro u v s t he
  have nn (k : I → ℕ) : (∏ i, q i ^ k i) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (H.1 i)
  have h : u=v := by
    funext i
    obtain ⟨p,hp,p3,pq,pj⟩ := H.2 i
    have readP (k : I → ℕ) (w : ℕ) :
        (encode q k w).factorization p = k i * (q i).factorization p := by
      unfold encode
      rw [Nat.factorization_mul (nn k) (by positivity),
        Nat.factorization_prod (fun j _ => pow_ne_zero _ (H.1 j))]
      simp only [Finsupp.add_apply,Finsupp.finset_sum_apply,Nat.factorization_pow,
        Finsupp.smul_apply,smul_eq_mul,Nat.factorization_eq_zero_of_not_dvd p3,
        mul_zero,add_zero]
      apply sum_eq_single_of_mem i (mem_univ _)
      intro j _ hj
      rw [Nat.factorization_eq_zero_of_not_dvd (pj j hj),mul_zero]
    apply Nat.eq_of_mul_eq_mul_right (hp.factorization_pos_of_dvd (H.1 i) pq)
    rw [←readP u s,←readP v t,he]
  subst v
  exact ⟨rfl,Nat.pow_right_injective (by omega : 2 ≤ 3)
    (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (nn u)) he)⟩

theorem area (h : ℕ) :
    6*(∑ k : Fin (h+1), k.val*(h-k.val)) = (h+1)*(h*(h-1)) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => i*(h-i))]
  have tri (n : ℕ) : 2*(∑ i ∈ range (n+1), i)=n*(n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,mul_add,ih]
      ring
  induction h with
  | zero => simp
  | succ h ih =>
    have step : (∑ i ∈ range (h+1+1), i*(h+1-i)) =
        (∑ i ∈ range (h+1), i*(h-i)) + ∑ i ∈ range (h+1), i := by
      rw [sum_range_succ,Nat.sub_self,mul_zero,add_zero,←sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      rw [show h+1-i=h-i+1 by omega,mul_add,mul_one]
    rw [step,mul_add,ih,Nat.add_sub_cancel_right]
    cases h with
    | zero => simp
    | succ h =>
      rw [Nat.add_sub_cancel_right]
      nlinarith [tri (h+1)]

theorem coord (h : I → ℕ) (i : I) :
    6*(∑ k : Counts h, (k i).val*(h i-(k i).val)) =
      Fintype.card (Counts h) * (h i*(h i-1)) := by
  let B := fun j => Fin (h j+1)
  let R := ∀ j : {j // j ≠ i}, B j
  let e := Equiv.piSplitAt i B
  let g := fun z : B i × R => z.1.val*(h i-z.1.val)
  rw [Fintype.sum_equiv e (fun k : Counts h => (k i).val*(h i-(k i).val)) g (fun _ => rfl),Fintype.card_congr e,Fintype.card_prod,
    Fintype.sum_prod_type]
  simp only [g,sum_const,card_univ,smul_eq_mul,←mul_sum]
  rw [mul_left_comm,area]
  simp only [B,Fintype.card_fin]
  ring

theorem closed (h a q : I → ℕ) (H : Private q) :
    6 * distinct h a q =
      (∏ i, (h i+1)) * (6 + ∑ i, h i*(h i-1)) := by
  rw [exactCount h a q (sep H),sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one]
  have key : 6*(∑ k : Counts h, slack h k) =
      Fintype.card (Counts h) * (∑ i, h i*(h i-1)) := by
    unfold slack
    rw [sum_comm,mul_sum,mul_sum]
    exact sum_congr rfl fun i _ => coord h i
  rw [mul_add,key]
  have eq : Fintype.card (Counts h) = ∏ i, (h i+1) := by
    unfold Counts
    rw [Fintype.card_pi]
    simp
  rw [eq]
  ring
end Q3Column
#print axioms Q3Column.sep
#print axioms Q3Column.closed
