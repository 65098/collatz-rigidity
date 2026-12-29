-- Lean 4.30.0-rc2. Collapse a split nonnegative mass table onto the heaviest incident column.
import StripPoolWords
namespace StripPoolFlow
open Finset Classical StripPoolWindows
noncomputable section
variable {V U : Finset ℕ} {w : ℕ → ℕ → ℝ} {M Q : ℝ}

def loadV (V : Finset ℕ) (w : ℕ → ℕ → ℝ) (j : ℕ) := ∑ i∈V,w i j
def row (U : Finset ℕ) (w : ℕ → ℕ → ℝ) (i : ℕ) := ∑ j∈U,w i j

theorem collapse (h : ∀ i∈V,∀ j∈U,0≤w i j) (p : ∀ i∈V,0<row U w i) :
    ∃ F : ℕ → ℕ, (∀ i∈V,F i∈U ∧ 0<w i (F i)) ∧
    ∑ j∈U,(loadV V w j)^2 ≤ ∑ j∈U,(∑ i∈cell V F j,row U w i)^2 := by
  have pick (i) (I : i∈V) :
      ∃ j∈U,0<w i j ∧ ∀ k∈U,0<w i k → loadV V w k ≤ loadV V w j := by
    have ne : (U.filter (fun k => 0<w i k)).Nonempty := by
      by_contra e
      apply (p i I).not_ge
      apply sum_nonpos
      intro k u
      exact le_of_not_gt (fun t => e ⟨k,mem_filter.mpr ⟨u,t⟩⟩)
    obtain ⟨j,J,m⟩ := exists_max_image _ (loadV V w) ne
    exact ⟨j,(mem_filter.mp J).1,(mem_filter.mp J).2,fun k u v => m k (mem_filter.mpr ⟨u,v⟩)⟩
  choose! F d a b using pick
  refine ⟨F,fun i I => ⟨d i I,a i I⟩,?_⟩
  let q := loadV V w
  let r := fun j => ∑ i∈cell V F j,row U w i
  have v : ∑ j∈U,(q j)^2 ≤ ∑ j∈U,r j*q j := by
    calc
      _ = ∑ j∈U,∑ i∈V,w i j*q j := by
        apply sum_congr rfl
        intro j _
        rw [←sum_mul,sq];rfl
      _ = ∑ i∈V,∑ j∈U,w i j*q j := sum_comm
      _ ≤ ∑ i∈V,row U w i*q (F i) := by
        apply sum_le_sum
        intro i I
        rw [row,sum_mul]
        apply sum_le_sum
        intro j J
        rcases (h i I j J).eq_or_lt with z|t
        · rw [←z,zero_mul,zero_mul]
        exact mul_le_mul_of_nonneg_left (b i I j J t) t.le
      _ = ∑ j∈U,r j*q j := by
        rw [←sum_fiberwise_of_maps_to (g:=F) (t:=U) d]
        apply sum_congr rfl
        intro j J
        unfold r cell
        rw [sum_mul]
        apply sum_congr rfl
        intro i I
        rw [(mem_filter.mp I).2]
  have x : 2*(∑ j∈U,r j*q j) ≤ (∑ j∈U,(q j)^2)+(∑ j∈U,(r j)^2) := by
    rw [mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro i _
    linarith only [sq_nonneg (q i-r i)]
  change (∑ j∈U,(q j)^2)≤∑ j∈U,(r j)^2
  linarith only [v,x]

theorem energy (h : ∀ i∈V,∀ j∈U,0≤w i j) (p : ∀ i∈V,0<row U w i)
    (b : ∀ i∈V,row U w i ≤ M)
    (c : ∀ F : ℕ → ℕ,(∀ i∈V,F i∈U ∧ 0<w i (F i)) →
      ∑ j∈U,((cell V F j).card:ℝ)^2 ≤ Q) :
    ∑ j∈U,(loadV V w j)^2 ≤ Q*M^2 := by
  obtain ⟨F,d,k⟩ := collapse h p
  apply k.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (c F d) (sq_nonneg M))
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  rw [←mul_pow]
  have sub : cell V F j⊆V := filter_subset ..
  apply pow_le_pow_left₀ (sum_nonneg fun i I => (p i (sub I)).le)
  simpa [nsmul_eq_mul] using sum_le_card_nsmul (cell V F j) _ M (fun i I => b i (sub I))
#print axioms collapse
#print axioms energy
end
end StripPoolFlow
