import PeriodLocate
import PeriodFlux

/-! Uniform low-site control at many clocks, independently of the weak tail. -/
namespace PeriodWindow
open Finset PeriodMoment PeriodFlow
noncomputable section

theorem positive (n : ℕ) : 0 ≤ correction n :=
  sum_nonneg (fun x _ => div_nonneg (v_nonneg n x) (by positivity))

theorem budget (N : ℕ) : (∑ n ∈ range N, correction n) ≤ N + (1:ℝ) := by
  have a : (∑ n ∈ range N, outer (n+1)) ≤ ∑ _n ∈ range N, (1:ℝ) :=
    sum_le_sum fun n _ => PeriodResidue.interval _ _ (fun _ h => mem_Ioc.mp h)
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at a
  have p : 0 ≤ massSum N := sum_nonneg (fun x _ => v_nonneg N x)
  have u := linear 0
  norm_num at u
  linarith only [p,u,a,PeriodFlow.telescope N]

def good (N : ℕ) := (Icc N (2*N)).filter fun n => correction n ≤ 4

theorem many (N : ℕ) : N+1 ≤ 2*(good N).card := by
  let B := Icc N (2*N) \ good N
  have sub : B ⊆ range (2*N+1) := by
    intro n a
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (mem_sdiff.mp a).1).2)
  have u : (∑ _n ∈ B, (4:ℝ)) ≤ ∑ n ∈ B, correction n := by
    apply sum_le_sum
    intro n a
    obtain ⟨b,c⟩ := mem_sdiff.mp a
    exact le_of_not_ge (fun h => c (mem_filter.mpr ⟨b,h⟩))
  have v := (u.trans (sum_le_sum_of_subset_of_nonneg sub (fun n _ _ => positive n))).trans
    (budget (2*N+1))
  rw [sum_const,nsmul_eq_mul] at v
  have e : B.card * 4 ≤ 2*N+1+1 := by exact_mod_cast v
  have h : B.card = (Icc N (2*N)).card - (good N).card :=
    card_sdiff_of_subset (filter_subset _ _)
  rw [Nat.card_Icc] at h
  omega

theorem low {n L : ℕ} {A : Finset ℕ} (s : A ⊆ period n)
    (size : ∀ x ∈ A, x ≤ L) :
    (∑ x ∈ A, v n x) ≤ (3*(L:ℝ)+1)*correction n := by
  unfold correction
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg s (fun x _ _ =>
    mul_nonneg (by positivity) (div_nonneg (v_nonneg n x) (by positivity))))
  apply sum_le_sum
  intro x a
  have e : (x:ℝ) ≤ L := by exact_mod_cast size x a
  rw [← mul_div_assoc, le_div_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) (v_nonneg n x)

theorem annulus {N n Y L : ℕ} {e C : ℝ} (a : n ∈ good N) (r : 0<n)
    (p : 0<C) (q : 0<e) (h : PeriodTransfer.weak n C)
    {A : Finset ℕ} (s : A ⊆ period n) (k : A.card ≤ n)
    (m : e*n ≤ ∑ y ∈ A, v n y)
    (lo : 16*(3*(L:ℝ)+1) ≤ e*n) (hi : 64*C*3^n < e^2*n*(Y:ℝ)^2) :
    e*n/4 < ∑ y ∈ A.filter (fun y => L < y ∧ y < Y), v n y := by
  let B := A.filter (fun y => y < Y)
  let D := B.filter (fun y => y ≤ L)
  have j := PeriodLocate.locate p q r h s k m hi
  have f := low (A := D) (L := L) ((filter_subset _ _).trans ((filter_subset _ _).trans s))
    (fun x u => (mem_filter.mp u).2)
  have g := f.trans (mul_le_mul_of_nonneg_left (mem_filter.mp a).2 (by positivity))
  have b := sum_sdiff (f := v n) (show D ⊆ B from filter_subset _ _)
  have eq : B \ D = A.filter (fun y => L < y ∧ y < Y) := by
    ext y
    simp only [B,D,mem_sdiff,mem_filter]
    rw [← not_le (a := y) (b := L)]
    tauto
  rw [eq] at b
  change e*n/2 < ∑ y ∈ B, v n y at j
  linarith only [j,g,b,lo]

#print axioms budget
#print axioms many
#print axioms low
#print axioms annulus
end
end PeriodWindow
