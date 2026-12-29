-- Lean 4.30.0-rc2, using Q2_OpenTerminal and PeriodClosed
import Q2OpenTerminal
namespace Q2PrefixExit
open Finset CrossScale PeriodMoment PeriodWindow PeriodFlux PeriodCap PeriodClosed Q2OpenTerminal
noncomputable section

def paths (A : Finset ℕ) (r : ℕ → ℕ) : Finset ℕ :=
  A.biUnion fun a => (range (r a+1)).image fun j => T^[j] a

theorem covers (A : Finset ℕ) (r : ℕ → ℕ) : A ⊆ paths A r := by
  intro a h
  exact mem_biUnion.mpr ⟨a,h,mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩⟩

theorem last (A : Finset ℕ) (r : ℕ → ℕ) :
    ((paths A r).filter fun x => T x ∉ paths A r) ⊆ A.image (fun a => T^[r a] a) := by
  intro x h
  obtain ⟨h,e⟩ := mem_filter.mp h
  obtain ⟨a,g,k⟩ := mem_biUnion.mp h
  obtain ⟨j,p,rfl⟩ := mem_image.mp k
  have u := mem_range.mp p
  by_cases b : j = r a
  · exact mem_image.mpr ⟨a,g,by rw [b]⟩
  exact (e (mem_biUnion.mpr ⟨a,g,mem_image.mpr
    ⟨j+1,mem_range.mpr (by omega),Function.iterate_succ_apply' T j a⟩⟩)).elim

theorem terminal {A : Finset ℕ} {r : ℕ → ℕ} {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (b : ∀ a ∈ A, let x := T^[r a] a
      T x ∉ paths A r → (if x%2=0 then v (n+1) x else kept n x) ≤ t) :
    out (paths A r) n ≤ ((A.image fun a => T^[r a] a).card:ℝ) * cap t := by
  apply le_trans (small (t := t) ?_)
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (last A r)) (cap_nonneg ht)
  intro x X e
  obtain ⟨a,h,rfl⟩ := mem_image.mp (last A r (mem_filter.mpr ⟨X,e⟩))
  exact b a h e

theorem budget {A : Finset ℕ} {r : ℕ → ℕ} {N n L : ℕ} {t : ℕ → ℝ}
    (a : n ∈ good N) (size : ∀ x ∈ paths A r, x ≤ L)
    (ht : ∀ j < n, 0 ≤ t j)
    (b : ∀ j < n, ∀ z ∈ A, let x := T^[r z] z
      T x ∉ paths A r → (if x%2=0 then v (j+1) x else kept j x) ≤ t j) :
    (∑ j ∈ range n, localDrift (mark (paths A r)) j) + (∑ j ∈ range n, ins (paths A r) j) ≤
      12*(L:ℝ)+4 + ((A.image fun z => T^[r z] z).card:ℝ) * ∑ j ∈ range n, cap (t j) := by
  apply (Q2OpenTerminal.signed a size).trans
  rw [mul_sum]
  exact add_le_add le_rfl (sum_le_sum fun j h => terminal (ht j (mem_range.mp h)) (b j (mem_range.mp h)))

#print axioms last
#print axioms terminal
#print axioms budget
end
end Q2PrefixExit
