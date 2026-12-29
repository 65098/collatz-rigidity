-- Lean 4.30.0-rc2. Every selected grid point belongs to a real late frame within the same tree pool.
import GuardBloomRich
namespace GuardBloomExplicit
open GuardBloomRich GuardBloomBands IslandPortSubgrid IslandPortFrameCost DepthEntropy Filter GateTest
open IslandPortMulti Classical
noncomputable section

set_option exponentiation.threshold 6400 in
theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∀ᶠ k in atTop, ∃ h, edge k≤h ∧ h<edge (k+1) ∧ width h=k ∧
      ∀ L : ℕ, 64≤L → L≤1024 →
      ∃ B D S I J, Grid h L B D S I J ∧ S⊆(roots k h).filter (Actor h (roots k h)) ∧
        Costly L B (2^((if L=64 then 39 else L-32)*B)) D S I J ∧ Costly L B (2^(h/256)) D S I J := by
  filter_upwards [GuardBloomRich.every bad] with k q
  obtain ⟨h,m,n,e,z,u⟩ := q
  refine ⟨h,m,n,e,?_⟩
  intro L p r
  have l : 2^1024≤h := (Nat.pow_le_pow_right (by decide : 0<2)
    (by decide : 1024≤6144)).trans z
  have sub : (roots k h).filter (Actor h (roots k h)) ⊆ DepthPool.pool h :=
    fun _ v => (GuardBloomGrid.inside (Finset.mem_filter.mp v).1).2
  obtain ⟨_,_,v⟩ := DepthScale.scale l
  have a : L≤DepthScale.width h := by unfold DepthScale.width;omega
  obtain ⟨n,E,T,A,C,s,f⟩ := DepthPacking.buildFrom sub
    (L:=L) (by omega) (by omega) (by omega) (a.trans v) u
  obtain ⟨B,D,S,I,J,g,t,q⟩ := IslandPortFrameCost.extract f (by omega) (by omega)
  have c := IslandPortFixed.fixed l p r g q
  refine ⟨B,D,S,I,J,g,t.trans s,?_,?_⟩
  · by_cases b : L=64
    · subst L
      rw [if_pos rfl]
      intro Y z
      have k (x : ℕ) : ∃ y : ℕ → ℝ, x∈S → y∈Y ∧ ∀ i<B,
          val D I J x i ∈ Set.Ico (y i) (y i+1/2^64) := by
        by_cases e : x∈S
        · obtain ⟨y,o⟩ := z x e
          exact ⟨y,fun _ => o⟩
        exact ⟨0,fun h => (e h).elim⟩
      choose y k' using k
      exact FrameAbsorb.sharp (by omega) g.2.1
        (q Y y (fun x e => (k' x e).1) (fun x e => (k' x e).2))
    rw [if_neg b]
    exact c
  intro Y z
  apply lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) ?_) (c Y z)
  have i := g.2.1
  rw [mul_assoc] at i
  rw [Nat.sub_mul]
  have := Nat.mul_le_mul_right B p
  omega

theorem sufficient (L : ℕ) (p : 64≤L) (r : L≤1024)
    (s : ∃ᶠ k in atTop, ∀ h, edge k≤h → h<edge (k+1) → ∀ B D S I J,
      Grid h L B D S I J → S⊆(roots k h).filter (Actor h (roots k h)) →
      ¬Costly L B (2^(h/256)) D S I J) : CollatzGoal.FinalBound := by
  apply CollatzGoal.criterion.mp
  intro x a
  by_contra z
  obtain ⟨k,f,h,l,b,_,q⟩ := (s.and_eventually (forced ⟨x,a,z⟩)).exists
  obtain ⟨B,D,S,I,J,g,t,_,v⟩ := q L p r
  exact f h l b B D S I J g t v
#print axioms forced
#print axioms sufficient
end
end GuardBloomExplicit
