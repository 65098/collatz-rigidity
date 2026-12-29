import ForestReversePrice
namespace ForestReverseMeet
open GuardLinkSharpSelect ForestGateFamily GuardDualTable GuardLinkFlowReal
open Finset Classical IslandPortRatioDirectPack IslandPortRatioGroupLayer
open CrossScale Clock24 Filter GateTest ForestSharpEdge IslandPortRatioRelayDrop
open ForestReversePrice
variable {n : ℕ} {D : ℕ → Data n} {S : Finset ℕ} {f : ℕ → ℕ}

def val (D : ℕ → Data n) (f : ℕ → ℕ) (i : ℕ) (c : Coord n) := out (D (f i)) c.1 c.2

def Meet (D : ℕ → Data n) (f : ℕ → ℕ) (S : Finset ℕ) :=
  ∀ c : Coord n,∃ t≤5*height n,∃ z≤2^stop n,∃ q,∀ i∈S,
    run (val D f i c) t=z ∧ odds (val D f i c) t=q

theorem compress (a : 2^128≤n) (p : Pool D)
    (r : ∀ i<sizeN n,IslandPortRatioRelayAvoid.Stable (D i))
    (s : ∀ i∈S,f i<sizeN n) (d : 2^(7909*height n/10000-height n/2)<S.card) :
    ∃ W⊆S,2^(2908*height n/10000)<W.card ∧ Meet D f W := by
  have ex (i) (I : i∈S) (c : Coord n) : ∃ t≤5*height n,run (val D f i c) t≤2^stop n :=
    IslandPortRatioRelayChain.reach (StripPoolFour.inside a (p.1 _ (s i I)).1 c.1 c.2)
      (r _ (s i I) c.1 c.2).2
  choose! T h using ex
  let Z := fun i c => run (val D f i c) (T i c)
  let Q := fun i c => odds (val D f i c) (T i c)
  let K : ℕ → Key n := fun i c =>
    (⟨T i c%(5*height n+1),Nat.mod_lt _ (by omega)⟩,
     ⟨Z i c%(2^stop n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩,
     ⟨Q i c%(5*height n+1),Nat.mod_lt _ (by omega)⟩)
  have read (i) (I : i∈S) (c : Coord n) :
      ((K i c).1.val,(K i c).2.1.val,(K i c).2.2.val)=(T i c,Z i c,Q i c) := by
    have q : Q i c≤5*height n := (ForestGateFiber.oddCount ..).trans (h i I c).1
    simp only [K,Nat.mod_eq_of_lt (Nat.lt_succ_of_le (h i I c).1),
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le (show Z i c≤2^stop n from (h i I c).2)),
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le q)]
  obtain ⟨W,w,b,e⟩ := IslandPortRatioFutureSync.pigeon K ((price a).trans_lt d)
  obtain ⟨j,J⟩ := card_pos.mp ((Nat.two_pow_pos _).trans b)
  refine ⟨W,w,b,?_⟩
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
      (`ForestReverseMeet.compress, #[`IslandPortRatioRelayChain.reach,`StripPoolFour.inside,
       `ForestGateFiber.oddCount,`IslandPortRatioFutureSync.pigeon,`ForestReversePrice.price])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestReverseMeet
