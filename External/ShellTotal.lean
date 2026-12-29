import ShellSharp
import ShellSum

/-! Distinct small cuts are counted once. Large cuts pay a harmonic tail. -/
namespace ShellTotal
open Finset ShellSlope ShellSharp CrossScale Clock24
variable {x L : ℕ} {U : Finset ℕ}
noncomputable section

theorem fiber {h : ℕ} (a : ∀ z ∈ U, candidate L x z) :
    U.filter (fun z => Nat.log2 z = h) ⊆ Q3ShellCount.box h := by
  intro z hz
  obtain ⟨m,rfl⟩ := mem_filter.mp hz
  have w := (a z m).1
  have n : z ≠ 0 := by omega
  exact mem_Ico.mpr ⟨Nat.log2_self_le n,lt_of_not_ge (fun t =>
    ((Nat.le_log2 n).mpr t).not_gt (Nat.lt_succ_self _))⟩

theorem small (l : 0<L) (p : 0<x) (g : Function.Injective (run x))
    (a : ∀ z ∈ U, candidate L x z) (b : ∀ z ∈ U, z < 2^L) :
    (U.card:ℝ) ≤ 44*((L:ℝ)+1)^3*rate^L := by
  have u : ∀ h ∈ U.image Nat.log2, h < L := by
    intro h hh
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hh
    have w := (a z hz).1
    exact lt_of_not_ge (fun t => (b z hz).not_ge ((Nat.le_log2 (by omega : z ≠ 0)).mp t))
  have q := ShellSum.head l (by norm_num [rate] : 3/2 ≤ rate) u
  have d : (U.card:ℝ) = ∑ _z ∈ U, (1:ℝ) := by simp
  rw [d,←sum_fiberwise_of_maps_to (g:=Nat.log2) (t:=U.image Nat.log2)
    (fun z hz => mem_image_of_mem _ hz)]
  apply le_trans _ (le_trans (mul_le_mul_of_nonneg_left q (by norm_num : (0:ℝ) ≤ 11))
    (le_of_eq (by ring)))
  rw [mul_sum]
  apply sum_le_sum
  intro h _
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact (ShellSharp.shell l p g (fiber (h:=h) a) (fun z hz => a z (mem_filter.mp hz).1)).trans
    (le_of_eq (by ring))

theorem large (l : 64 ≤ L) (p : 0<x) (g : Function.Injective (run x))
    (a : ∀ z ∈ U, candidate L x z) (b : ∀ z ∈ U, 2^L ≤ z) :
    (∑ z ∈ U, 1/(z:ℝ)) ≤ 55*((L:ℝ)+1)^3*(rate/2)^L*ShellSum.D := by
  have u : ∀ h ∈ U.image Nat.log2, L ≤ h := by
    intro h hh
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hh
    have w := (a z hz).1
    exact (Nat.le_log2 (by omega : z ≠ 0)).mpr (b z hz)
  have q := ShellSum.tail l (by norm_num [rate] : 0 ≤ rate/2) (by norm_num [rate]) u
  rw [←sum_fiberwise_of_maps_to (g:=Nat.log2) (t:=U.image Nat.log2)
    (fun z hz => mem_image_of_mem _ hz)]
  apply le_trans _ (le_trans (mul_le_mul_of_nonneg_left q (by norm_num : (0:ℝ) ≤ 11))
    (le_of_eq (by ring)))
  rw [mul_sum]
  apply sum_le_sum
  intro h _
  have d := fiber (h:=h) a
  apply le_trans (b:=∑ _z ∈ U.filter (fun z => Nat.log2 z = h), 1/(2:ℝ)^h)
  · refine sum_le_sum (fun z hz => one_div_le_one_div_of_le (by positivity) ?_)
    exact_mod_cast (mem_Ico.mp (d hz)).1
  rw [sum_const,nsmul_eq_mul]
  apply le_trans (mul_le_mul_of_nonneg_right (ShellSharp.shell (by omega : 0<L) p g d
    (fun z hz => a z (mem_filter.mp hz).1)) (by positivity : (0:ℝ) ≤ 1/2^h))
  rw [div_pow]
  exact le_of_eq (by ring)

#print axioms small
#print axioms large
end
end ShellTotal
