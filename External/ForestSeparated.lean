import ForestTwinCost
import IslandPortVisitPack

namespace ForestSeparated
open IslandPortVisitBand IslandPortVisitBill IslandPortVisitCut IslandPortSquareClock
open GuardSourceTower IslandPortThin IslandPortLateFee ForestFast ForestTwin GateTest CrossScale

theorem pairs {K : ℕ → ℕ → ℕ → ℕ} {A : ℕ → ℕ} {i x j y W : ℕ}
    (p : x∈low base 0 i) (l : i≤j) (m : y∈lane (clock A) (pool K A) i x j)
    (w : 96≤W) (b : j≤W^8) :
    ∃ U : Finset ℕ, rank (index j) ≤ W*(U.card+2) ∧
      (∀ k∈U, i+W≤k ∧ k+W≤j ∧ k∈block (index j) ∧
        y%2^(k+1)∈lane (clock A) (fast K) i x k ∧ code k (y%2^(k+1))=code j y ∧
        (∃ m t, run y m=run (y%2^(k+1)) t) ∧
        ∀ m t, m≤j+1+(j-k) → t+(j+1+(j-k)-m)<2^((j-k)/48) →
          run y m≠run (y%2^(k+1)) t) ∧
      ∀ k∈U, ∀ u∈U, k<u → k+W≤u := by
  classical
  obtain ⟨v,e⟩ := Finset.mem_filter.mp m
  have z := (Finset.mem_inter.mp (Finset.mem_sdiff.mp v).1).1
  obtain ⟨V,r,g,f⟩ := IslandPortVisitPack.late (K:=K) (IslandPortSquareClock.mono A)
    l p (y:=y) (Finset.mem_filter.mpr ⟨z,e⟩) (by omega : 0<W)
  let U := V.filter fun k => k+W≤j
  have s : U ⊆ V := Finset.filter_subset _ _
  have one : (V \ U).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha c hc
    obtain ⟨u,h⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨t,q⟩ := Finset.mem_sdiff.mp hc
    have d := (g a u).2.1
    have n := (g c t).2.1
    rcases lt_trichotomy a c with o|o|o
    · exact (h (Finset.mem_filter.mpr ⟨u,(f a u c t o).trans n.le⟩)).elim
    · exact o
    exact (q (Finset.mem_filter.mpr ⟨t,(f c t a u o).trans d.le⟩)).elim
  have c := Finset.card_sdiff_add_card_eq_card s
  refine ⟨U,r.trans (Nat.mul_le_mul_left W (by omega)),?_,
    fun k a u d => f k (s a) u (s d)⟩
  intro k a
  obtain ⟨u,h⟩ := Finset.mem_filter.mp a
  obtain ⟨o,t,hh,dd,cc⟩ := g k u
  have cv {j y} (q : y∈DepthPool.pool j) : Converges y :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp q).1).1).2.1.1.2.1
  obtain ⟨M,gm⟩ := cv (Finset.mem_sdiff.mp z).1
  obtain ⟨N,gn⟩ := cv (Finset.mem_sdiff.mp (Finset.mem_filter.mp dd).1).1
  refine ⟨o,h,hh,dd,cc,⟨M,N,gm.trans gn.symm⟩,?_⟩
  intro m t'
  exact ForestTwinCost.delay K A v t.le (by omega)
    (b.trans (Nat.pow_le_pow_left (by omega) 8))

#print axioms pairs
end ForestSeparated
