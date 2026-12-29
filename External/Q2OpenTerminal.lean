-- Lean 4.30.0-rc2. A finite region with an arbitrary exit set.
import PeriodClosed
namespace Q2OpenTerminal
open Finset CrossScale PeriodMoment PeriodWindow PeriodFlux PeriodCap PeriodClosed
noncomputable section

def out (S : Finset ℕ) (n : ℕ) :=
  (∑ y ∈ Icc 1 (3^(n+1)), if 2*y∈S ∧ y∉S then cap (v (n+1) (2*y)) else 0) +
    ∑ x ∈ period n, if x∈S ∧ T x∉S then cap (kept n x) else 0
def ins (S : Finset ℕ) (n : ℕ) :=
  (∑ y ∈ Icc 1 (3^(n+1)), if 2*y∉S ∧ y∈S then cap (v (n+1) (2*y)) else 0) +
    ∑ x ∈ period n, if x∉S ∧ T x∈S then cap (kept n x) else 0
theorem split (S : Finset ℕ) (n : ℕ) :
    flux (mark S) n = out S n - ins S n := by
  unfold flux out ins
  rw [add_sub_add_comm,←sum_sub_distrib,←sum_sub_distrib]
  congr 1
  · apply sum_congr rfl
    intro y _
    by_cases a : 2*y∈S <;> by_cases b : y∈S <;> simp [mark,a,b]
  apply sum_congr rfl
  intro x _
  by_cases a : x∈S <;> by_cases b : T x∈S <;> simp [mark,a,b]

theorem signed {N n L : ℕ} (a : n ∈ good N) {S : Finset ℕ}
    (size : ∀ x ∈ S, x ≤ L) :
    (∑ j ∈ range n, localDrift (mark S) j) + (∑ j ∈ range n, ins S j) ≤
      12*(L:ℝ)+4 + ∑ j ∈ range n, out S j := by
  have p (x : ℕ) : 0 ≤ mark S x := by unfold mark; split <;> norm_num
  have m : 0 ≤ mass (mark S) 0 :=
    sum_nonneg (fun x _ => mul_nonneg (p x) (cap_nonneg (v_nonneg _ _)))
  have u : 0 ≤ ∑ j ∈ range n, rim (mark S) (j+1) :=
    sum_nonneg (fun _ _ => sum_nonneg (fun x _ =>
      mul_nonneg (p x) (cap_nonneg (v_nonneg _ _))))
  have k := (upper S (n := n) size).trans
    (mul_le_mul_of_nonneg_left (mem_filter.mp a).2 (by positivity))
  have h := telescope (mark S) n
  simp_rw [split S] at h
  rw [sum_sub_distrib] at h
  linarith only [m,u,k,h]

theorem small {S : Finset ℕ} {n : ℕ} {t : ℝ}
    (b : ∀ x ∈ S, T x ∉ S → (if x%2=0 then v (n+1) x else kept n x) ≤ t) :
    out S n ≤ ((S.filter fun x => T x ∉ S).card:ℝ) * cap t := by
  let R := S.filter fun x => T x ∉ S
  let E := (Icc 1 (3^(n+1))).filter fun y => 2*y∈S ∧ y∉S
  let O := (period n).filter fun x => x∈S ∧ T x∉S
  have i : E.image (fun y => 2*y) ∪ O ⊆ R := by
    intro x X
    rcases mem_union.mp X with e|o
    · obtain ⟨y,Y,rfl⟩ := mem_image.mp e
      have h : T (2*y)=y := by unfold T;split <;> omega
      exact mem_filter.mpr ⟨(mem_filter.mp Y).2.1,by rw [h];exact (mem_filter.mp Y).2.2⟩
    exact mem_filter.mpr (mem_filter.mp o).2
  have d : Disjoint (E.image (fun y => 2*y)) O := by
    apply disjoint_left.mpr
    intro x X Y
    obtain ⟨y,_,rfl⟩ := mem_image.mp X
    have := (mem_period.mp (mem_filter.mp Y).1).2.2
    omega
  have h := card_le_card i
  rw [card_union_of_disjoint d,card_image_of_injective _ (by intro a b e;dsimp at e;omega)] at h
  have e : (∑ y ∈ E,cap (v (n+1) (2*y)))≤∑ _y ∈ E,cap t := by
    apply sum_le_sum
    intro y Y
    have j : T (2*y)=y := by unfold T;split <;> omega
    obtain ⟨g,k⟩ := (mem_filter.mp Y).2
    apply cap_mono (v_nonneg ..)
    simpa using b _ g (by rwa [j])
  have o : (∑ x ∈ O,cap (kept n x))≤∑ _x ∈ O,cap t := by
    apply sum_le_sum
    intro x X
    obtain ⟨g,k⟩ := (mem_filter.mp X).2
    have q := (mem_period.mp (mem_filter.mp X).1).2.2
    apply cap_mono (sub_nonneg.mpr (div_le_self (v_nonneg n x) (by simp)))
    simpa [q,kept] using b _ g k
  unfold out
  rw [←sum_filter,←sum_filter]
  apply (add_le_add e o).trans
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,←add_mul]
  apply mul_le_mul_of_nonneg_right (by exact_mod_cast h)
  rcases le_total 0 t with u|u
  · exact cap_nonneg u
  · unfold cap; exact mul_nonneg_of_nonpos_of_nonpos u ((min_le_left ..).trans u)
#print axioms signed
#print axioms small
end
end Q2OpenTerminal
