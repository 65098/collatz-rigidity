-- Lean 4.30.0-rc2. Pay for all final clocks and both sides only once.
import IslandPortRatioRelayHeavy
namespace IslandPortRatioRelayCommon
open ForestGateFamily Finset Classical FloorVisits StripPreSpan StripNearTest CrossScale Clock24
open IslandPortRatioRelayChain IslandPortRatioDirectPack IslandPortRatioRelayDrop
open IslandPortRatioGroupPrice IslandPortRatioRelayDensity IslandPortRatioRelayTop
open IslandPortRatioRelayMask GuardDualTable GuardLinkFlowReal IslandPortRatioRelayAvoid
noncomputable section
variable {n b z : ℕ} {D : ℕ → Data n} {V : Finset ℕ}
open IslandPortRatioRelayRead

open ForestReverseMeet ForestSharpEdge IslandPortRatioRelayHeavy
theorem common (a : 2^128≤n) (p : Pool D) (r : ∀ i<sizeN n,Stable (D i))
    (sub : V⊆range (sizeN n)) (H : (sizeN n-V.card)*factor n<sizeN n) :
    ∃ W⊆V,Thick D W ∧ Meet D id W := by
  have s i (I : i∈V) : id i<sizeN n := mem_range.mp (sub I)
  have h0 := (StripPoolRates.room a).1
  have f : 2≤factor n := Nat.le_trans (by decide : 2≤2^1)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have m := (Nat.mul_le_mul_left _ f).trans_lt H
  have v : 0<V.card := by omega
  have z : 0<tax n := Fintype.card_pos
  have d : Fintype.card (ForestReversePrice.Key n)*((V.card-1)/tax n)<V.card :=
    (Nat.mul_div_le (V.card-1) (tax n)).trans_lt (by omega)
  have ex (i) (I : i∈V) (c : Coord n) : ∃ t≤5*height n,run (val D id i c) t≤2^stop n :=
    IslandPortRatioRelayChain.reach (StripPoolFour.inside a (p.1 _ (s i I)).1 c.1 c.2)
      (r _ (s i I) c.1 c.2).2
  choose! T h using ex
  let Z := fun i c => run (val D id i c) (T i c)
  let Q := fun i c => odds (val D id i c) (T i c)
  let K : ℕ → ForestReversePrice.Key n := fun i c =>
    (⟨T i c%(5*height n+1),Nat.mod_lt _ (by omega)⟩,
     ⟨Z i c%(2^stop n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩,
     ⟨Q i c%(5*height n+1),Nat.mod_lt _ (by omega)⟩)
  have read (i) (I : i∈V) (c : Coord n) :
      ((K i c).1.val,(K i c).2.1.val,(K i c).2.2.val)=(T i c,Z i c,Q i c) := by
    have q : Q i c≤5*height n := (ForestGateFiber.oddCount ..).trans (h i I c).1
    simp only [K,Nat.mod_eq_of_lt (Nat.lt_succ_of_le (h i I c).1),
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le (show Z i c≤2^stop n from (h i I c).2)),
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le q)]
  obtain ⟨W,w,b,e⟩ := IslandPortRatioFutureSync.pigeon K d
  obtain ⟨j,J⟩ := card_pos.mp (Nat.zero_lt_of_lt b)
  have budget := (Nat.div_lt_iff_lt_mul z).mp b
  refine ⟨W,w,thick a p r (w.trans sub) (by omega),?_⟩
  intro c
  refine ⟨T j c,(h j (w J) c).1,Z j c,(h j (w J) c).2,Q j c,?_⟩
  intro i I
  have eq := read i (w I) c
  rw [e i I j J,read j (w J) c] at eq
  simp only [Prod.mk.injEq] at eq
  rw [eq.1]
  exact ⟨eq.2.1.symm,eq.2.2.symm⟩
#print axioms common
end
end IslandPortRatioRelayCommon
