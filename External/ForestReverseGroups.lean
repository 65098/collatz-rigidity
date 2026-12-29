import GuardLinkSharpGroups
import ForestReverseEdge
namespace ForestReverseGroups
open GuardLinkSharpSelect ForestSharpGroups
open ForestGateFamily GuardDualTable GuardLinkFlowReal IslandPortRatioFutureCode
open Finset Classical IslandPortRatioDirectPack IslandPortRatioGroupLayer IslandPortRatioGroupTrim
open CrossScale Clock24 IslandPortRatioFutureAvoid Filter GateTest IslandPortRatioGroupJoint
open ForestSharpEdge ForestSharpDelay
variable {n : ℕ} {D : ℕ → Data n} {V : Finset ℕ} {F : ℕ → Key n}

def Batch (q : ℕ) (D : ℕ → Data n) (V : Finset ℕ) (F : ℕ → Key n) :=
  ∃ S : Finset ℕ,2^(7909*height n/10000-q)<S.card ∧ ∃ f : ℕ → ℕ,
    (∀ i∈S,f i∈V ∧ ∃ U⊆cell V F (F (f i)),2^(8*height n/1000000)<U.card ∧ Apart D U ∧ Diverse D U) ∧
    ∀ i∈S,∀ j∈S,i≠j → F (f i)≠F (f j) ∧
      ∀ x∈cell V F (F (f i)),∀ y∈cell V F (F (f j)),∀ l b k c,
      ∀ t≤height n+2*q,∀ u≤height n+2*q,run (out (D x) l b) t≠run (out (D y) k c) u

theorem groups (a : 2^128≤n) (p : Pool D) (r : ∀ i<sizeN n,Stable (D i)) (h : Full D) :
    ∃ V F G,Structure D V F G ∧ TogetherAt D V F ∧ ∀ q≤7909*height n/10000,Batch q D V F := by
  obtain ⟨V,F,G,s,_,g,⟨f,m,d⟩,_⟩ := h
  refine ⟨V,F,G,s,g,?_⟩
  intro q Q
  let Z := fun i (c : Coord n) => run (out (D (f i)) c.1 c.2) (height n)
  let A := range (2^(791*height n/1000))
  have ok (i) (I : i∈A) := m i (mem_range.mp I)
  have sep : ∀ i∈A,∀ j∈A,i≠j → ∀ c e,Z i c≠Z j e := by
    intro i I j J ne c e
    exact ((d i (mem_range.mp I) j (mem_range.mp J) ne).2 _ (ok i I) rfl _ (ok j J) rfl
      c.1 c.2 e.1 e.2).2 _ le_rfl
  obtain ⟨S,u,big,no⟩ := ForestSharpGraph.thin A (ForestReverseEdge.Link Z q) _ _
    (fun i _ => ForestReverseEdge.few Z A q sep i) (by unfold A;rw [card_range];exact ForestReverseRoom.room a Q)
  refine ⟨S,big,f,?_,?_⟩
  · intro i I
    have M := ok i (u I)
    refine ⟨M,GuardLinkSharpSelect.extract a p r (fun _ h => s.1 (IslandPortRatioGroupTrim.mem.mp h).1) (s.2.2.2.1 _ M).1 ?_⟩
    intro x X y Y l b
    exact (g x (IslandPortRatioGroupTrim.mem.mp X).1 y (IslandPortRatioGroupTrim.mem.mp Y).1
      ((IslandPortRatioGroupTrim.mem.mp X).2.trans (IslandPortRatioGroupTrim.mem.mp Y).2.symm) l b _ le_rfl)
  intro i I j J ne
  refine ⟨(d i (mem_range.mp (u I)) j (mem_range.mp (u J)) ne).1,?_⟩
  intro x X y Y l b k c t T v W e
  have L := (g x (IslandPortRatioGroupTrim.mem.mp X).1 _ (ok i (u I)) (IslandPortRatioGroupTrim.mem.mp X).2 l b _ le_rfl).1
  have R := (g y (IslandPortRatioGroupTrim.mem.mp Y).1 _ (ok j (u J)) (IslandPortRatioGroupTrim.mem.mp Y).2 k c _ le_rfl).1
  rcases le_total v t with o|o
  · have E := forward o T e
    rw [shifted (out (D x) l b) (height n) (2*q),shifted (out (D y) k c) (height n) (2*q),L,R] at E
    exact no i I j J ne ⟨(l,b),(k,c),t-v,by omega,E⟩
  have E := forward o W e.symm
  rw [shifted (out (D x) l b) (height n) (2*q),shifted (out (D y) k c) (height n) (2*q),L,R] at E
  exact no j J i I ne.symm ⟨(k,c),(l,b),v-t,by omega,E⟩

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,∃ D : ℕ → Data n,Pool D ∧ ∃ V F G,Structure D V F G ∧ TogetherAt D V F ∧ ∀ q≤7909*height n/10000,Batch q D V F := by
  apply (IslandPortRatioGroupJoint.forced bad).mono
  rintro n ⟨a,_,_,_,_,_,D,p,r,_,j⟩
  exact ⟨D,p,groups a.1 p r j⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestReverseGroups.groups, #[`ForestSharpGroups.forward,`GuardLinkSharpSelect.extract,
        `ForestSharpGraph.thin,`ForestReverseRoom.room,`ForestReverseEdge.few,``shifted]),
      (`ForestReverseGroups.forced, #[`IslandPortRatioGroupJoint.forced,`ForestReverseGroups.groups])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestReverseGroups
