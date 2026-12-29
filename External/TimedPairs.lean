import TimedProgression
namespace TimedPairs
open Finset Classical TimedShift TimedRows TimedMean GridVisit CrossScale
noncomputable section
variable {J w x t : ℕ}

def good (J x w : ℕ) := (range w).filter fun v => visits 32 J (x+v)
def pairs (t x w : ℕ) := ((range w) ×ˢ (range w)).filter fun z =>
    run (x+z.1) t ≠ run (x+z.1+z.2) t
def key (z : ℕ × ℕ) := (min z.1 z.2,max z.1 z.2-min z.1 z.2)

theorem inject (h : 32*2^t ≤ x) (J w : ℕ) :
    (good J x w).card*(w-(good J x w).card) ≤ (pairs t x w).card := by
  let A := good J x w
  have e : (range w \ A).card = w-A.card := by
    rw [card_sdiff_of_subset (show A ⊆ range w from filter_subset ..),card_range]
  change A.card*(w-A.card) ≤ _
  rw [←e,←card_product]
  apply card_le_card_of_injOn key
  · rintro ⟨i,j⟩ m
    obtain ⟨a,b⟩ := mem_product.mp m
    obtain ⟨c,d⟩ := mem_filter.mp a
    obtain ⟨p,q⟩ := mem_sdiff.mp b
    have l := mem_range.mp c
    have r := mem_range.mp p
    have u : run (x+i) t ≠ run (x+j) t := fun g =>
      q (mem_filter.mpr ⟨p,move (by omega) g d⟩)
    apply mem_filter.mpr
    constructor
    · exact mem_product.mpr ⟨mem_range.mpr (by unfold key;dsimp;omega),
        mem_range.mpr (by unfold key;dsimp;omega)⟩
    · dsimp only [key]
      rw [show x+min i j+(max i j-min i j)=x+max i j by omega]
      rcases le_total i j with s|s
      · simpa [min_eq_left s,max_eq_right s]
      · rw [min_eq_right s,max_eq_left s]
        exact Ne.symm u
  · rintro ⟨i,j⟩ m ⟨k,l⟩ n eq
    obtain ⟨a,b⟩ := mem_product.mp m
    obtain ⟨c,d⟩ := mem_product.mp n
    have neq : i ≠ l := fun e => (mem_sdiff.mp d).2 (e ▸ a)
    simp only [key,Prod.mk.injEq] at eq ⊢
    omega

theorem fee (t x w : ℕ) : (pairs t x w).card =
    ∑ c ∈ range w, ∑ i ∈ range w, different t (x+i) (x+i+c) := by
  unfold pairs
  rw [←mul_one ((filter _ _).card),←smul_eq_mul,←sum_const,sum_filter,sum_product,sum_comm]
  simp [different]

theorem perRow (J N w i t : ℕ) (a : 32*2^t ≤ N*w) :
    row J w N i * (w-row J w N i) ≤
      ∑ c ∈ range w, ∑ j ∈ range w, different t (N*w+i*w+j) (N*w+i*w+j+c) := by
  have b : row J w N i = (good J (N*w+i*w) w).card := by
    simp [row,cell,bit,good]
  rw [b,←fee]
  exact inject (by omega) _ _
#print axioms perRow
end
end TimedPairs
