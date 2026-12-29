-- Lean 4.30.0-rc2. A single shared label can succeed at fewer than d actual return windows.
import IslandPortMenuPool
namespace IslandPortMenuHits
open IslandPortMenuPool IslandPortMenuFee IslandPortMultiAnchor StripAnchor Classical
open IslandPortVisitBand IslandPortVisitBill IslandPortVisitCut IslandPortSquareClock
open GuardSourceTower IslandPortThin IslandPortLateFee ForestFast ForestTwin GateTest CrossScale
noncomputable section
variable {C : ℕ → ℕ → ℕ → Finset ℕ} {Z : ℕ → ℕ → ℕ → ℕ → Table}
theorem fewer {j y W d c : ℕ} {U : Finset ℕ}
    (f : y<2^(j+1)) (v : y∉IslandPortMenuPool.loss C Z j) (w : 96≤W) (b : j≤W^8)
    (a : ∀ k∈U, W≤k ∧ k≤j) (g : sep W U) (q : 0<d) (m : c∈C j W d) :
    (U.filter (fun k => hit (Z j W d c) W (k+1) y)).card < d := by
  by_contra! r
  obtain ⟨S,t,z⟩ := Finset.le_card_iff_exists_subset_card.mp r
  let V := S.image Nat.succ
  have e : V.card=d := (Finset.card_image_of_injective _ Nat.succ_injective).trans z
  have h : ∀ k∈V,W≤k ∧ k≤j+1 := by
    intro k p
    obtain ⟨u,l,rfl⟩ := Finset.mem_image.mp p
    have := a u (Finset.mem_filter.mp (t l)).1
    omega
  have u : sep W V := by
    intro i l k o
    obtain ⟨n,s,rfl⟩ := Finset.mem_image.mp l
    obtain ⟨r,b,rfl⟩ := Finset.mem_image.mp o
    have := g n (Finset.mem_filter.mp (t s)).1 r (Finset.mem_filter.mp (t b)).1
    omega
  obtain ⟨k,p,no⟩ := fails f v w b (Finset.card_pos.mp (e.symm ▸ q : 0<V.card)) h u
    (c:=c) (by rwa [e])
  obtain ⟨n,l,rfl⟩ := Finset.mem_image.mp p
  rw [e] at no
  exact no (Finset.mem_filter.mp (t l)).2

theorem pairs {K : ℕ → ℕ → ℕ → ℕ} {A : ℕ → ℕ} {i x j y W : ℕ}
    (p : x∈low base 0 i) (l : i≤j) (m : y∈lane (clock A) (pool K A) i x j)
    (w : 96≤W) (b : j≤W^8) (v : y∉IslandPortMenuPool.loss C Z j) :
    ∃ U : Finset ℕ, rank (index j) ≤ W*(U.card+2) ∧
      (∀ k∈U, i+W≤k ∧ k+W≤j ∧ k∈block (index j) ∧
        y%2^(k+1)∈lane (clock A) (fast K) i x k ∧ code k (y%2^(k+1))=code j y ∧
        (∃ m t, run y m=run (y%2^(k+1)) t) ∧
        ∀ m t, m≤j+1+(j-k) → t+(j+1+(j-k)-m)<2^((j-k)/48) →
          run y m≠run (y%2^(k+1)) t) ∧
      sep W U ∧ ∀ d>0, ∀ c∈C j W d,
        (U.filter (fun k => hit (Z j W d c) W (k+1) y)).card < d := by
  obtain ⟨U,r,t,g⟩ := ForestSeparated.pairs p l m w b
  have f := Finset.mem_range.mp (ForestTwinHarmonic.fits K j (Finset.mem_filter.mp m).1)
  refine ⟨U,r,t,g,fun d q c z => fewer f v w b ?_ g q z⟩
  intro k a
  obtain ⟨e,u,_⟩ := t k a
  omega
#print axioms pairs
end
end IslandPortMenuHits
