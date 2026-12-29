-- Lean 4.30.0-rc2. Simultaneous integer control for arbitrary nonnested ratios.
import IslandPortRatioQuietChain
import ForestRatioScale
namespace IslandPortRatioQuietControl
open Finset Classical
noncomputable section
variable {ι : Type} [Fintype ι] {R : ℕ} {u v : ι → ℤ}
def Y (R : ℕ) (u v : ι → ℤ) (i : ι) (x : ℕ) := (R:ℤ)*(u i*x/v i)
def error (R : ℕ) (u v : ι → ℤ) (i : ι) (x : ℕ) := (R:ℤ)*(u i*x%v i)
theorem identity (i : ι) (x : ℕ) :
    v i*Y R u v i x-u i*((R:ℤ)*x) = -error R u v i x := by
  unfold Y error
  linear_combination (R:ℤ)*Int.emod_add_mul_ediv (u i*x) (v i)
theorem simultaneous (p : 0<R) (t : ∀ i,0<v i) (u : ι → ℤ)
    (Z : Finset ℕ) (m : ℕ) (h : R^Fintype.card ι*m<Z.card) :
    ∃ W⊆Z,m<W.card ∧ ∀ i,∀ x∈W,∀ y∈W,
      |v i*(Y R u v i x-Y R u v i y)-u i*((R:ℤ)*x-R*y)| < v i := by
  have b (i : ι) (x : ℕ) : 0≤error R u v i x/v i ∧ error R u v i x/v i<R := by
    unfold error
    exact ⟨Int.ediv_nonneg (mul_nonneg (Int.natCast_nonneg _) (Int.emod_nonneg _ (t i).ne')) (t i).le,
      (Int.ediv_lt_iff_lt_mul (t i)).mpr
        (mul_lt_mul_of_pos_left (Int.emod_lt_of_pos _ (t i)) (by exact_mod_cast p))⟩
  let tag (x : ℕ) (i : ι) : Fin R := ⟨(error R u v i x/v i).toNat,by have := b i x;omega⟩
  have ex : ∃ c : ι → Fin R,m<(Z.filter fun x => tag x=c).card := by
    by_contra! q
    apply h.not_ge
    calc
      _ ≤ (univ.biUnion fun c => Z.filter fun x => tag x=c).card :=
        card_le_card (fun x H => mem_biUnion.mpr ⟨tag x,mem_univ _,mem_filter.mpr ⟨H,rfl⟩⟩)
      _ ≤ _ := card_biUnion_le.trans ((sum_le_sum (fun c _ => q c)).trans (by simp))
  obtain ⟨c,w⟩ := ex
  refine ⟨_,filter_subset _ Z,w,?_⟩
  intro i x X y Q
  have e := congrArg Fin.val (congrFun ((mem_filter.mp X).2.trans (mem_filter.mp Q).2.symm) i)
  change (error R u v i x/v i).toNat=(error R u v i y/v i).toNat at e
  have eq : error R u v i x/v i=error R u v i y/v i := by
    have := b i x;have := b i y;omega
  have dx := Int.emod_add_mul_ediv (error R u v i x) (v i)
  rw [eq] at dx
  have dy := Int.emod_add_mul_ediv (error R u v i y) (v i)
  have := Int.emod_nonneg (error R u v i x) (t i).ne'
  have := Int.emod_nonneg (error R u v i y) (t i).ne'
  have := Int.emod_lt_of_pos (error R u v i x) (t i)
  have := Int.emod_lt_of_pos (error R u v i y) (t i)
  rw [mul_sub,mul_sub (u i),sub_sub_sub_comm,identity,identity,abs_lt]
  omega
#print axioms simultaneous
end
end IslandPortRatioQuietControl
