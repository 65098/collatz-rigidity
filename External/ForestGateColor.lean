import ForestReverseResult
namespace ForestGateColor
open GuardLinkSharpSelect ForestGateFamily GuardDualTable GuardLinkFlowReal
open Finset Classical IslandPortRatioDirectPack IslandPortRatioGroupLayer
open CrossScale Clock24 Filter GateTest ForestSharpEdge IslandPortRatioRelayDrop
open ForestReversePrice
open ForestReverseMeet

theorem color {n : ℕ} (a : 2^128≤n) {D : ℕ → Data n} (p : Pool D)
    (r : ∀ i<sizeN n,IslandPortRatioRelayAvoid.Stable (D i))
    {V : Finset ℕ} (s : V⊆range (sizeN n)) (d : sizeN n<2*V.card) :
    ∃ W⊆V,sizeN n<2*(Fintype.card (ForestReversePrice.Key n)*W.card) ∧ Meet D id W := by
  have sub (i) (I : i∈V) := mem_range.mp (s I)
  have ex (i) (I : i∈V) (c : Coord n) : ∃ t≤5*height n,run (val D id i c) t≤2^stop n :=
    IslandPortRatioRelayChain.reach (StripPoolFour.inside a (p.1 _ (sub i I)).1 c.1 c.2)
      (r _ (sub i I) c.1 c.2).2
  choose! T h using ex
  let Z := fun i c => run (val D id i c) (T i c)
  let Q := fun i c => odds (val D id i c) (T i c)
  let K : ℕ → Key n := fun i c =>
    (⟨T i c%(5*height n+1),Nat.mod_lt _ (by omega)⟩,
     ⟨Z i c%(2^stop n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩,
     ⟨Q i c%(5*height n+1),Nat.mod_lt _ (by omega)⟩)
  have read (i) (I : i∈V) (c : Coord n) :
      ((K i c).1.val,(K i c).2.1.val,(K i c).2.2.val)=(T i c,Z i c,Q i c) := by
    have q : Q i c≤5*height n := (ForestGateFiber.oddCount ..).trans (h i I c).1
    simp only [K,Nat.mod_eq_of_lt (Nat.lt_succ_of_le (h i I c).1),
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le (show Z i c≤2^stop n from (h i I c).2)),
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le q)]
  let m := sizeN n / (2*Fintype.card (Key n))
  have q : Fintype.card (Key n)*m < V.card := by
    have u : 2*(Fintype.card (Key n)*m) ≤ sizeN n := by
      rw [←mul_assoc]
      exact Nat.mul_div_le _ _
    omega
  obtain ⟨W,w,b,e⟩ := IslandPortRatioFutureSync.pigeon K q
  obtain ⟨j,J⟩ := card_pos.mp ((Nat.zero_le m).trans_lt b)
  refine ⟨W,w,?_,?_⟩
  · have pos : 0 < Fintype.card (Key n) := Fintype.card_pos
    rw [←mul_assoc, mul_comm]
    exact (Nat.div_lt_iff_lt_mul (Nat.mul_pos (by decide) pos)).mp b
  intro c
  refine ⟨T j c,(h j (w J) c).1,Z j c,(h j (w J) c).2,Q j c,?_⟩
  intro i I
  have eq := read i (w I) c
  rw [e i I j J,read j (w J) c] at eq
  simp only [Prod.mk.injEq] at eq
  rw [eq.1]
  exact ⟨eq.2.1.symm,eq.2.2.symm⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestGateColor.color, #[`IslandPortRatioRelayChain.reach,`StripPoolFour.inside,
       `ForestGateFiber.oddCount,`IslandPortRatioFutureSync.pigeon,`Nat.mul_div_le])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestGateColor
