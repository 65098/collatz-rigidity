-- Lean 4.30.0-rc2. Pairwise disjoint initial orbit segments on a surviving harmonic pool.
import IslandPortAncestorDelay
namespace IslandPortAncestorPack
open IslandPortVisitBand IslandPortVisitBill IslandPortVisitCut IslandPortSquareClock
open GuardSourceTower IslandPortThin IslandPortLateFee ForestFast ForestTwin GateTest CrossScale
open IslandPortMenuFee (bits)
open IslandPortAncestorDelay Filter Classical
noncomputable section

def clean (K : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ) (R : ℝ) (j : ℕ) :=
  (pool K A j \ GuardRatioHarmonic.cheap (pool K A) R j) \ bad j

theorem survives (K : ℕ → ℕ → ℕ → ℕ) {A : ℕ → ℕ} (va : IslandPortIterLog.Valid A)
    (z : ∃ x, 0<x ∧ ¬Converges x) (R : ℝ) : ¬Summable (mass (clean K A R)) :=
  IslandPortMenuPool.survives fits K va z R

theorem pairs {K : ℕ → ℕ → ℕ → ℕ} {A : ℕ → ℕ} {i x j y W : ℕ} {R : ℝ}
    (p : x∈low base 0 i) (l : i≤j) (m : y∈lane (clock A) (clean K A R) i x j)
    (w : 96≤W) (b : j≤W^8) (z : W^8+1<2^(bits W)) :
    ∃ U : Finset ℕ, rank (index j) ≤ W*(U.card+2) ∧
      (∀ k∈U, i+W≤k ∧ k+W≤j ∧ k∈block (index j) ∧
        y%2^(k+1)∈lane (clock A) (fast K) i x k ∧ code k (y%2^(k+1))=code j y ∧
        (∃ m t, run y m=run (y%2^(k+1)) t) ∧
        ∀ m t, m≤j+1+(j-k) → t+(j+1+(j-k)-m)<2^((j-k)/48) →
          run y m≠run (y%2^(k+1)) t) ∧
      ∀ k∈U, ∀ u∈U, k<u → k+W≤u ∧
        ∀ t≤k+1+W, ∀ n≤u+1+W, run (y%2^(k+1)) t ≠ run (y%2^(u+1)) n := by
  obtain ⟨q,r⟩ := Finset.mem_filter.mp m
  obtain ⟨v,e⟩ := Finset.mem_sdiff.mp q
  have s := (Finset.mem_sdiff.mp v).1
  obtain ⟨U,g,a,f⟩ := ForestSeparated.pairs (K:=K) (A:=A) (y:=y) p l
    (Finset.mem_filter.mpr ⟨s,r⟩) w b
  refine ⟨U,g,a,fun k t u h d => ⟨f k t u h d,?_⟩⟩
  intro T c n o
  have l1 := (a k t).2.1
  have l2 := (a u h).2.1
  have h1 : k+1<2^(bits W) := by omega
  have e2 : 2^(bits W)*2≤2^(W/48) := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by unfold bits;omega)
  exact Ne.symm (IslandPortAncestorDelay.delay
    (Finset.mem_range.mp (ForestTwinHarmonic.fits K j s)) e w b (f k t u h d)
    (by omega) h1 o (t:=T) (by omega))
#print axioms survives
#print axioms pairs
end
end IslandPortAncestorPack
