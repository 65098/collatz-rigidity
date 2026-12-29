import ForestReverseMeet
import ForestReverseRelay
namespace ForestReverseResult
open GuardLinkSharpSelect ForestSharpGroups
open ForestGateFamily GuardDualTable GuardLinkFlowReal IslandPortRatioFutureCode
open Finset Classical IslandPortRatioDirectPack IslandPortRatioGroupLayer IslandPortRatioGroupTrim
open CrossScale Clock24 IslandPortRatioFutureAvoid Filter GateTest IslandPortRatioGroupJoint
open ForestSharpEdge ForestSharpDelay
variable {n : ℕ} {D : ℕ → Data n} {V : Finset ℕ} {F : ℕ → Key n}

open ForestReverseMeet IslandPortRatioRelayDrop

def Cascade (D : ℕ → Data n) (V : Finset ℕ) (F : ℕ → Key n) :=
  ∃ S : Finset ℕ,2^(2908*height n/10000)<S.card ∧ ∃ f : ℕ → ℕ,
    (∀ i∈S,f i∈V ∧ ∃ U⊆cell V F (F (f i)),2^(8*height n/1000000)<U.card ∧ Apart D U ∧ Diverse D U) ∧
    (∀ i∈S,∀ j∈S,i≠j → F (f i)≠F (f j) ∧
      ∀ x∈cell V F (F (f i)),∀ y∈cell V F (F (f j)),∀ l b k c,
      ∀ t≤height n+2*(height n/2),∀ u≤height n+2*(height n/2),
        run (out (D x) l b) t≠run (out (D y) k c) u) ∧
    ∀ l b,∃ t≤5*height n,height n+2*(height n/2)<t ∧ ∃ z≤2^stop n,∃ q,
      ∀ i∈S,∀ x∈cell V F (F (f i)),run (out (D x) l b) t=z ∧ odds (out (D x) l b) t=q

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,∃ D : ℕ → Data n,Pool D ∧ ∃ V F G,Structure D V F G ∧ TogetherAt D V F ∧ Cascade D V F := by
  apply (ForestReverseRelay.forced bad).mono
  rintro n ⟨a,D,p,r,V,F,G,s,g,h⟩
  obtain ⟨A,d,f,m,e⟩ := h (height n/2) (by omega)
  obtain ⟨S,u,big,w⟩ := compress a p r (f:=f) (S:=A)
    (fun i I => mem_range.mp (s.1 (m i I).1)) d
  refine ⟨D,p,V,F,G,s,g,S,big,f,fun i I => m i (u I),fun i I j J => e i (u I) j (u J),?_⟩
  intro l b
  obtain ⟨t,T,z,Z,q,Q⟩ := w (l,b)
  have self (i) (I : i∈S) : f i∈cell V F (F (f i)) :=
    IslandPortRatioGroupTrim.mem.mpr ⟨(m i (u I)).1,rfl⟩
  have late : height n+2*(height n/2)<t := by
    by_contra! early
    obtain ⟨i,I,j,J,ne⟩ := Finset.one_lt_card.mp
      ((Nat.one_le_two_pow.trans_lt big) : 1<S.card)
    exact (e i (u I) j (u J) ne).2 _ (self i I) _ (self j J) l b l b t early t early
      ((Q i I).1.trans (Q j J).1.symm)
  refine ⟨t,T,late,z,Z,q,?_⟩
  intro i I x X
  obtain ⟨L,R⟩ := g x (IslandPortRatioGroupTrim.mem.mp X).1 _ (m i (u I)).1
    (IslandPortRatioGroupTrim.mem.mp X).2 l b t (by omega)
  exact ⟨L.trans (Q i I).1,R.trans (Q i I).2⟩

open Lean in
run_cmd do
  let n := `ForestReverseResult.forced
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestReverseRelay.forced,`ForestReverseMeet.compress,
      `Finset.one_lt_card,`IslandPortRatioGroupTrim.mem] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end ForestReverseResult
