-- Lean 4.30.0-rc2. Concrete summable deletion and a simultaneous surviving grid.
import IslandPortQuarterPool
import IslandPortPredictBand
namespace IslandPortGapJoin
open IslandPortEarliestFee IslandPortGapLane GuardSourceTower StripWidths Classical
open IslandPortOnline IslandPortSubgrid GuardBloomBands GateTest Filter
noncomputable section

def P (h : ℕ) := DepthPool.pool h \ StripLaw.except h
theorem reg : ∀ i, ∀ x∈P i, Regular i x := fun _ _ p => Finset.mem_sdiff.mp p
def slots (h x : ℕ) := Finset.Ico h (h+gap h x+1)
def now := charged P (IslandPortGapNear.menu slots)
theorem nowPaid : Summable (mass now) :=
  IslandPortGapNear.times reg slots (fun i x _ => by unfold slots;rw [Nat.card_Ico];omega)
theorem present {h x : ℕ} (v : x∈low P 0 h) : x∈now h := by
  have p := (reg h x (Finset.mem_filter.mp v).1).1
  have u := Finset.mem_range.mp (GuardBloomCost.fitsPool h p)
  refine Finset.mem_filter.mpr ⟨p,h,le_rfl,x,v,?_⟩
  rw [IslandPortGapNear.menu,if_pos (show h∈slots h x from Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩)]
  exact Finset.mem_filter.mpr ⟨p,Nat.mod_eq_of_lt u⟩

theorem union {A B : Pool} (p : Summable (mass A)) (q : Summable (mass B)) :
    Summable (mass (fun h => A h ∪ B h)) := by
  apply Summable.of_nonneg_of_le (fun _ => by unfold mass;positivity) _ (p.add q)
  intro h
  simp only [mass,←add_div,←Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_union_le _ _)) (by positivity)

variable (K : ℕ → ℕ → ℕ → ℕ)
def drop (j : ℕ) := StripLaw.except j ∪ (now j ∪ (IslandPortQuarterPool.small j ∪
  (charged P IslandPortGapNear.small j ∪ charged P (IslandPortGapScale.bundle K) j)))
theorem paid : Summable (mass (drop K)) :=
  union StripLaw.paid (union nowPaid (union IslandPortQuarterPool.paid
    (union (IslandPortGapNear.paid reg) (IslandPortGapScale.paid K reg))))

def Free (j y : ℕ) :=
  IslandPortQuarterPool.widthAt (j+1)<gap j y ∧
  ∃ i x, x∈low P 0 i ∧ y%2^(i+1)=x ∧ i+gap i x<j ∧ (gap i x).sqrt<gap j y ∧
    ∀ m≤j, ((K i x m+1)^2*(m+1)^2)^2≤j-i → K i x m<gap j y

theorem free {j y : ℕ} (v : y∈DepthPool.pool j) (n : y∉drop K j) : Free K j y := by
  simp only [drop,Finset.mem_union,not_or] at n
  obtain ⟨i,l,x,a,t⟩ := IslandPortReturn.earliest
    (S:=P) (fun h => Finset.sdiff_subset.trans (GuardBloomCost.fitsPool h))
    (Finset.mem_sdiff.mpr ⟨v,n.1⟩ : y∈P j)
  have b : i≤j := Nat.le_of_lt_succ (Finset.mem_range.mp l)
  have e := (Finset.mem_filter.mp t).2
  refine ⟨?_,i,x,a,e,?_,?_,?_⟩
  · by_contra! z
    exact n.2.2.1 (Finset.mem_filter.mpr ⟨v,z⟩)
  · by_contra! z
    apply n.2.1
    refine Finset.mem_filter.mpr ⟨v,i,b,x,a,?_⟩
    rw [IslandPortGapNear.menu,if_pos (show j∈slots i x from Finset.mem_Ico.mpr ⟨b,by omega⟩)]
    exact Finset.mem_filter.mpr ⟨v,e⟩
  · by_contra! z
    exact n.2.2.2.1 (Finset.mem_filter.mpr ⟨v,i,b,x,a,Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨v,z⟩,e⟩⟩)
  intro m u g
  by_contra! z
  apply n.2.2.2.2
  refine Finset.mem_filter.mpr ⟨v,i,b,x,a,Finset.mem_biUnion.mpr
    ⟨m,Finset.mem_range.mpr (by omega),?_⟩⟩
  rw [IslandPortGapScale.part,if_pos g]
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨v,z⟩,e⟩

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∀ᶠ k in atTop, ∃ j, edge k≤j ∧ j<edge (k+1) ∧
      ∀ L : ℕ, 64≤L → L≤1024 →
      ∃ B D S I J, Grid j L B D S I J ∧ Light L B D S I J ∧
        ∀ y∈S, Free K j y := by
  filter_upwards [IslandPortPredictBand.forced _ (paid K) bad] with k a
  obtain ⟨j,m,n,_,p⟩ := a
  refine ⟨j,m,n,fun L l u => ?_⟩
  obtain ⟨B,D,S,I,J,g,s,v⟩ := p L l u
  refine ⟨B,D,S,I,J,g,v,fun y e => free K (g.1 e) ?_⟩
  exact (Finset.mem_sdiff.mp (GuardSourceGrid.sub _ _ _ _ (Finset.mem_filter.mp (s e)).1)).2
#print axioms present
#print axioms forced
end
end IslandPortGapJoin
