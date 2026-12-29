import ForestTreeList
import ForestTreeSplit
namespace ForestTreeLevels
open ForestGateFamily GuardDualTable Finset Classical GuardLinkFlowReal ForestGridSize
open IslandPortRatioRelayDrop ForestGridResult FloorVisits CrossScale Clock24
open IslandPortRatioDirectPack ForestTreeCells IslandPortRatioRelayMatch
variable {n b c i : ℕ} {D : ℕ → Data n} {U : Finset ℕ}

theorem child (h : Branches D U) (l : stop n≤b) (u : b≤IslandPortRatioRelayTop.top n)
    (le : b≤c) {k : ℕ} (K : k∈cell D U b i) : cell D U c k⊆cell D U b i := by
  intro x X
  obtain ⟨v,g⟩ := mem_filter.mp (nested h l u (mem_filter.mp K).1 le X)
  exact mem_filter.mpr ⟨v,fun j d => ForestTreeKey.trans ((mem_filter.mp K).2 j d) (g j d)⟩

theorem upper (a : 2^128≤n) (p : Pool D)
    (r : ∀ i<sizeN n,IslandPortRatioRelayAvoid.Stable (D i))
    (s : U⊆range (sizeN n)) (h : Branches D U)
    (l : stop n≤b) (le : b≤c) (u : c≤IslandPortRatioRelayTop.top n)
    (I : i∈U) {A : Finset ℕ} (sub : A⊆cell D U b i)
    (diff : ∀ x∈A,∀ y∈A,x≠y → ¬same D c x y) :
    A.card≤2^(c-b+32*height n/1000000) := by
  have v := le.trans u
  have cap : (cell D U b i).card≤2^(995001*height n/1000000-b) := by
    apply ForestGridUpper.bound (y:=mark b (D i) 0 false) a p r ((filter_subset ..).trans s) l v
    intro x X
    obtain ⟨w,e⟩ := mem_filter.mp X
    exact ⟨0,false,(ForestTreeMark.equal a p r (mem_range.mp (s I)) (mem_range.mp (s w))
      l v 0 false (e 0 false)).symm⟩
  apply ForestTreeCount.few (cell D U b i) A (cell D U c) (width n-(c+height n/50000))
  · exact fun _ X => child h l v le (sub X)
  · exact fun _ X => (full h (l.trans le) u (mem_filter.mp (sub X)).1).2.1
  · exact fun _ X _ Y ne => dis (diff _ X _ Y ne)
  apply cap.trans
  have := ForestTreeCount.room a u
  apply Nat.pow_le_pow_right (by decide)
  unfold IslandPortRatioRelayTop.top at u
  omega

theorem lower (a : 2^128≤n) (p : Pool D)
    (r : ∀ i<sizeN n,IslandPortRatioRelayAvoid.Stable (D i))
    (s : U⊆range (sizeN n)) (h : Branches D U)
    (l : stop n≤b) (gap : b+33*height n/1000000≤c)
    (u : c≤IslandPortRatioRelayTop.top n) (I : i∈U) :
    ∃ A⊆cell D U b i,2^(c-(b+33*height n/1000000))<A.card ∧
      (∀ x∈A,cell D U c x⊆cell D U b i) ∧
      ∀ x∈A,∀ y∈A,x≠y → Disjoint (cell D U c x) (cell D U c y) ∧
        ∀ j d j' d',mark c (D x) j d≠mark c (D y) j' d' := by
  have le : b≤c := by omega
  have v := le.trans u
  have sub : cell D U b i⊆range (sizeN n) := (filter_subset ..).trans s
  obtain ⟨A,w,g,e⟩ := ForestTreeSplit.split a p r sub (l.trans le) u gap (full h l v I).2.1
  refine ⟨A,w,g,fun _ X => child h l v le (w X),?_⟩
  intro x X y Y ne
  refine ⟨dis ?_,e x X y Y ne⟩
  intro E
  exact e x X y Y ne 0 false 0 false (ForestTreeMark.equal a p r (mem_range.mp (sub (w X)))
    (mem_range.mp (sub (w Y))) (l.trans le) u _ _ (E 0 false))

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTreeLevels.child, #[`ForestTreeCells.nested,`ForestTreeKey.trans]),
      (`ForestTreeLevels.upper, #[`ForestGridUpper.bound,`ForestTreeCount.few,`ForestTreeCount.room,
        `ForestTreeMark.equal,`ForestTreeCells.full,`ForestTreeCells.dis,`ForestTreeLevels.child]),
      (`ForestTreeLevels.lower, #[`ForestTreeSplit.split,`ForestTreeMark.equal,
        `ForestTreeCells.full,`ForestTreeCells.dis,`ForestTreeLevels.child])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestTreeLevels
