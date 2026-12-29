-- Lean 4.30.0-rc2. Disjoint fresh digit intervals at comparable-gap returns in one late lane.
import IslandPortSquareClock
namespace IslandPortVisitPack
open IslandPortVisitBand IslandPortVisitBill IslandPortVisitCut IslandPortVisitLane
open GuardSourceTower IslandPortThin IslandPortLateFee ForestFast Classical
noncomputable section

theorem pack {V : Finset ℕ} {h W : ℕ} (p : 0<W) (l : ∀ t∈V,h≤t) :
    ∃ U ⊆ V, V.card ≤ W*(U.card+1) ∧ (∀ t∈U,h+W≤t) ∧
      ∀ t∈U, ∀ u∈U, t<u → t+W≤u := by
  let A := V.filter fun t => h+W≤t
  let B := V.filter fun t => ¬h+W≤t
  have s : B ⊆ Finset.Ico h (h+W) := by
    intro t v
    obtain ⟨a,b⟩ := Finset.mem_filter.mp v
    exact Finset.mem_Ico.mpr ⟨l t a,by omega⟩
  have z : B.card ≤ W := by simpa using Finset.card_le_card s
  let F := fun r => A.filter fun i => i%W=r
  obtain ⟨r,_,b⟩ := Finset.exists_max_image (Finset.range W) (fun r => (F r).card)
    ⟨0,Finset.mem_range.mpr p⟩
  have c : A.card≤W*(F r).card := by
    have sub : A ⊆ (Finset.range W).biUnion F := fun i t =>
      Finset.mem_biUnion.mpr ⟨i%W,Finset.mem_range.mpr (Nat.mod_lt i p),Finset.mem_filter.mpr ⟨t,rfl⟩⟩
    apply ((Finset.card_le_card sub).trans Finset.card_biUnion_le).trans
    simpa [smul_eq_mul] using Finset.sum_le_card_nsmul (Finset.range W) (fun r => (F r).card) (F r).card b
  have q : A.card+B.card=V.card := Finset.card_filter_add_card_filter_not _
  refine ⟨F r,(Finset.filter_subset _ _).trans (Finset.filter_subset _ _),?_,
    fun _ v => (Finset.mem_filter.mp (Finset.mem_filter.mp v).1).2,?_⟩
  · rw [Nat.mul_add,mul_one];omega
  intro t v u w d
  have a := Nat.mod_add_div t W
  have e := Nat.mod_add_div u W
  rw [(Finset.mem_filter.mp v).2] at a
  rw [(Finset.mem_filter.mp w).2] at e
  have g : t/W<u/W := Nat.lt_of_mul_lt_mul_left (show W*(t/W)<W*(u/W) by omega)
  have k := Nat.mul_le_mul_left W g
  rw [Nat.mul_succ] at k
  omega

theorem late {K : ℕ → ℕ → ℕ → ℕ} {T : ℕ → ℕ} (a : Monotone T)
    {h x j y W : ℕ} (l : h≤j) (r : x∈low base 0 h) (p : y∈lane T (keep K T) h x j) (w : 0<W) :
    ∃ U : Finset ℕ, rank (index j) ≤ W*(U.card+1) ∧
      (∀ t∈U, h+W≤t ∧ t<j ∧ t∈block (index j) ∧
        y%2^(t+1)∈lane T (fast K) h x t ∧ code t (y%2^(t+1))=code j y) ∧
      ∀ t∈U, ∀ u∈U, t<u → t+W≤u := by
  obtain ⟨m,b⟩ := after K T a l r p
  obtain ⟨U,z,q,f,g⟩ := pack (V:=history (far K T) j y) w (fun t v => (b t v).1)
  exact ⟨U,m.trans q,fun t v => ⟨f t v,(b t (z v)).2⟩,g⟩
#print axioms late
end
end IslandPortVisitPack
