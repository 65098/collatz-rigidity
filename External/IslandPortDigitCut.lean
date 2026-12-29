-- Lean 4.30.0-rc2. Quadratic summable accounting following StripLowOdd.cap.
import IslandPortDigitPrice
namespace IslandPortDigitCut
open IslandPortDigitPrice GuardSourceTower CrossScale Clock24 Finset Classical
noncomputable section
def block (j n k : ℕ) := (range (2^n)).biUnion fun m =>
  (range (2^n)).biUnion fun t => bucket j n k m t
theorem count {j n k : ℕ} (e : 8*n≤k+1) (l : k<j) (w : 1≤n) :
    (block j n k).card * (2^n)^4 ≤ 2^(j+1) := by
  have h : (block j n k).card≤2^n*(2^n*(2^(j-k)*(2^n*(2^n*2^(k+1-8*n))))) := by
    apply card_biUnion_le.trans
    apply (sum_le_card_nsmul _ _ (2^n*(2^(j-k)*(2^n*(2^n*2^(k+1-8*n))))) (fun m a => ?_)).trans
    · rw [card_range,smul_eq_mul]
    apply card_biUnion_le.trans
    exact (sum_le_card_nsmul _ _ _ (fun t b => one e l w (mem_range.mp a) (mem_range.mp b))).trans_eq
      (by rw [card_range,smul_eq_mul])
  apply (Nat.mul_le_mul_right _ h).trans
  rw [← pow_mul,← pow_add,← pow_add,← pow_add,← pow_add,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)
def casesAt (j : ℕ) := ((Finset.range (j+1)) ×ˢ Finset.range (j+1)).filter
  fun p => j+1≤2^p.1 ∧ 8*p.1≤p.2+1 ∧ p.2<j ∧ 1≤p.1
def bad (j : ℕ) := (casesAt j).biUnion fun p => block j p.1 p.2

theorem cap (j : ℕ) : (bad j).card * (j+1)^2 ≤ 2^(j+1) := by
  have a : (casesAt j).card ≤ (j+1)^2 := by
    apply (Finset.card_le_card (Finset.filter_subset _ _)).trans
    rw [Finset.card_product,Finset.card_range,pow_two]
  have b : (bad j).card*(j+1)^4≤(j+1)^2*2^(j+1) := by
    apply (Nat.mul_le_mul_right _ Finset.card_biUnion_le).trans
    rw [Finset.sum_mul]
    apply (Finset.sum_le_card_nsmul _ _ (2^(j+1)) (fun p t => ?_)).trans
    · rw [smul_eq_mul];exact Nat.mul_le_mul_right _ a
    obtain ⟨_,l,v⟩ := Finset.mem_filter.mp t
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l 4)).trans (count v.1 v.2.1 v.2.2)
  rw [show 4=2+2 by decide,pow_add,← mul_assoc,mul_comm ((j+1)^2) (2^(j+1))] at b
  exact Nat.le_of_mul_le_mul_right b (by positivity)

theorem paid : Summable (mass bad) := by
  have z : Summable (fun h : ℕ => 1/((h:ℝ)+1)^2) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1<2))
  apply Summable.of_nonneg_of_le (fun i => by unfold mass;positivity) _ z
  intro i
  unfold mass
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast cap i


theorem low {y j n k m t : ℕ} (f : y<2^(j+1)) (s : 2^j≤y) (v : y∉bad j)
    (w : j+1≤2^n) (e : 8*n≤k+1) (l : k<j) (u : 1≤n) (a : m<2^n) (b : t<2^n)
    (h : run y m=run (y%2^(k+1)) t) :
    (∃ i<m, run y i%2=1 ∧ 3*run y i+1<2^(11*n)) ∨
    (∃ i<t, run (y%2^(k+1)) i%2=1 ∧ 3*run (y%2^(k+1)) i+1<2^(11*n)) := by
  by_contra! q
  apply v
  exact mem_biUnion.mpr ⟨(n,k),mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_range.mpr (by dsimp;omega),mem_range.mpr (by dsimp;omega)⟩,
      w,e,l,u⟩,mem_biUnion.mpr ⟨m,mem_range.mpr a,mem_biUnion.mpr ⟨t,mem_range.mpr b,
      mem_filter.mpr ⟨mem_range.mpr f,s,h,q.1,q.2⟩⟩⟩⟩
#print axioms paid
#print axioms low
end
end IslandPortDigitCut
