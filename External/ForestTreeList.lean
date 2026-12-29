import ForestTreeCells
import ForestTreeMark
import ForestTreeCount
namespace ForestTreeList
open ForestGateFamily GuardDualTable Finset Classical GuardLinkFlowReal ForestGridSize
open IslandPortRatioRelayDrop ForestGridResult FloorVisits CrossScale Clock24
open IslandPortRatioDirectPack ForestTreeCells IslandPortRatioRelayMatch
variable {n b : ℕ} {D : ℕ → Data n} {U : Finset ℕ}

theorem few (a : 2^128≤n) (p : Pool D)
    (r : ∀ i<sizeN n,IslandPortRatioRelayAvoid.Stable (D i))
    (s : U⊆range (sizeN n)) (h : Branches D U)
    (l : stop n≤b) (u : b≤IslandPortRatioRelayTop.top n)
    (y : ℕ) (I : Finset ℕ) (v : I⊆U)
    (hit : ∀ i∈I,∃ j d,mark b (D i) j d=y)
    (diff : ∀ i∈I,∀ k∈I,i≠k → ¬same D b i k) : I.card≤2^(32*height n/1000000) := by
  let S := U.filter fun i => ∃ j d,mark b (D i) j d=y
  have cap := ForestGridUpper.bound (b:=b) (y:=y) a p r (S:=S)
    ((filter_subset ..).trans s) l u (fun _ X => (mem_filter.mp X).2)
  apply ForestTreeCount.few S I (cell D U b) (width n-(b+height n/50000))
  · intro i X k K
    obtain ⟨j,d,e⟩ := hit i X
    obtain ⟨w,g⟩ := mem_filter.mp K
    exact mem_filter.mpr ⟨w,j,d,(ForestTreeMark.equal a p r (mem_range.mp (s (v X)))
      (mem_range.mp (s w)) l u j d (g j d)).symm.trans e⟩
  · exact fun _ X => (full h l u (v X)).2.1
  · exact fun _ X _ Y ne => dis (diff _ X _ Y ne)
  exact cap.trans (Nat.pow_le_pow_right (by decide) (ForestTreeCount.room a u))

theorem cover (a : 2^128≤n) (p : Pool D)
    (r : ∀ i<sizeN n,IslandPortRatioRelayAvoid.Stable (D i))
    (s : U⊆range (sizeN n)) (h : Branches D U)
    (l : stop n≤b) (u : b≤IslandPortRatioRelayTop.top n) (y : ℕ) :
    ∃ I⊆U,I.card≤2^(32*height n/1000000) ∧
      ∀ i∈U,(∃ j d,mark b (D i) j d=y) → ∃ k∈I,i∈cell D U b k := by
  let S := U.filter fun i => ∃ j d,mark b (D i) j d=y
  let A := S.image (cell D U b)
  have ex (C) (H : C∈A) := mem_image.mp H
  choose! f g e using ex
  let I := A.image f
  have sub : I⊆S := image_subset_iff.mpr g
  have v : I⊆U := sub.trans (filter_subset ..)
  refine ⟨I,v,few a p r s h l u y I v (fun _ X => (mem_filter.mp (sub X)).2) ?_,?_⟩
  · intro i X k K ne E
    obtain ⟨C,H,rfl⟩ := mem_image.mp X
    obtain ⟨B,J,rfl⟩ := mem_image.mp K
    apply ne
    congr 1
    rw [←e C H,←e B J]
    ext x
    simp only [cell,mem_filter]
    exact and_congr_right fun _ =>
      ⟨fun q j d => ForestTreeKey.trans (ForestTreeKey.symm (E j d)) (q j d),
       fun q j d => ForestTreeKey.trans (E j d) (q j d)⟩
  intro i X Y
  have t : cell D U b i∈A := mem_image_of_mem _ (mem_filter.mpr ⟨X,Y⟩ : i∈S)
  refine ⟨_,mem_image_of_mem f t,?_⟩
  rw [e _ t]
  exact (full h l u X).1

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTreeList.few, #[`ForestGridUpper.bound,`ForestTreeCount.few,`ForestTreeCount.room,
        `ForestTreeMark.equal,`ForestTreeCells.full,`ForestTreeCells.dis]),
      (`ForestTreeList.cover, #[`ForestTreeList.few,`ForestTreeKey.trans,`ForestTreeKey.symm,`ForestTreeCells.full])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestTreeList
