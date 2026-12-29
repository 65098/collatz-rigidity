import ForestTreeKey
namespace ForestTreeCells
open ForestGateFamily GuardDualTable Finset Classical GuardLinkFlowReal ForestGridSize
open IslandPortRatioRelayDrop ForestGridResult FloorVisits CrossScale Clock24
noncomputable section
variable {n b c i k : ℕ} {D : ℕ → Data n} {U : Finset ℕ}
def same (D : ℕ → Data n) (b i k : ℕ) :=
  ∀ j d,ForestTreeKey.Same b (out (D i) j d) (out (D k) j d)
def cell (D : ℕ → Data n) (U : Finset ℕ) (b i : ℕ) :=
  U.filter (same D b i)

theorem dis (h : ¬same D b i k) : Disjoint (cell D U b i) (cell D U b k) := by
  apply disjoint_left.mpr
  intro x X Y
  apply h
  intro j d
  exact ForestTreeKey.trans ((mem_filter.mp X).2 j d) (ForestTreeKey.symm ((mem_filter.mp Y).2 j d))

theorem full (h : Branches D U) (l : stop n≤b) (u : b≤IslandPortRatioRelayTop.top n)
    (I : i∈U) :
    i∈cell D U b i ∧ 2^(width n-(b+height n/50000))<(cell D U b i).card ∧
    StripRelayGrid.Joint n b D id (cell D U b i) := by
  obtain ⟨A,s,v,g,m,_⟩ := h b l u i I
  have sub : A⊆cell D U b i := by
    intro x X
    refine mem_filter.mpr ⟨s X,?_⟩
    intro j d
    obtain ⟨t,_,z,q,r⟩ := m j d
    exact ⟨t,z,(r i v).1,(r x X).1,(r i v).2.trans (r x X).2.symm⟩
  refine ⟨sub v,g.trans_le (card_le_card sub),?_⟩
  intro j d
  obtain ⟨t,T,z,q,r⟩ := m j d
  refine ⟨t,T,z,q,?_⟩
  intro x X
  obtain ⟨w,y,P,Q,E⟩ := (mem_filter.mp X).2 j d
  obtain ⟨rfl,rfl⟩ := ForestTreeKey.unique P (r i v).1
  exact ⟨Q,E.symm.trans (r i v).2⟩

theorem nested (h : Branches D U) (l : stop n≤b) (u : b≤IslandPortRatioRelayTop.top n)
    (I : i∈U) (le : b≤c) : cell D U c i⊆cell D U b i := by
  obtain ⟨v,_,m⟩ := full h l u I
  intro x X
  refine mem_filter.mpr ⟨(mem_filter.mp X).1,?_⟩
  intro j d
  obtain ⟨_,_,_,_,r⟩ := m j d
  exact ForestTreeKey.lower le ((mem_filter.mp X).2 j d) (r i v).1
end

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTreeCells.dis, #[`ForestTreeKey.trans,`ForestTreeKey.symm]),
      (`ForestTreeCells.full, #[`ForestTreeKey.unique,`Finset.card_le_card]),
      (`ForestTreeCells.nested, #[`ForestTreeCells.full,`ForestTreeKey.lower])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestTreeCells
