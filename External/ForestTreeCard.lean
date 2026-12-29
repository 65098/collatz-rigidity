import ForestTreeLevels

namespace ForestTreeCard
open ForestGateFamily GuardDualTable Finset Classical ForestTreeCells
open IslandPortRatioRelayDrop ForestGridResult IslandPortRatioDirectPack
variable {n b c i : ℕ} {D : ℕ → Data n} {U : Finset ℕ}

noncomputable def children (D : ℕ → Data n) (U : Finset ℕ) (b c i : ℕ) :=
  (cell D U b i).image (cell D U c)

theorem bounds (a : 2^128≤n) (p : Pool D)
    (r : ∀ i<sizeN n,IslandPortRatioRelayAvoid.Stable (D i))
    (s : U⊆range (sizeN n)) (h : Branches D U)
    (l : stop n≤b) (gap : b+33*height n/1000000≤c)
    (u : c≤IslandPortRatioRelayTop.top n) (I : i∈U) :
    2^(c-(b+33*height n/1000000))<(children D U b c i).card ∧
      (children D U b c i).card≤2^(c-b+32*height n/1000000) := by
  have le : b≤c := by omega
  constructor
  · obtain ⟨A,w,g,_,d⟩ := ForestTreeLevels.lower a p r s h l gap u I
    have inj : Set.InjOn (cell D U c) A := by
      intro x X y Y e
      by_contra ne
      have v := (full h (l.trans le) u (mem_filter.mp (w X)).1).1
      exact disjoint_left.mp (d x X y Y ne).1 v (e ▸ v)
    apply g.trans_le
    rw [←card_image_of_injOn inj]
    exact card_le_card (image_mono (cell D U c) w)
  let C := children D U b c i
  have ex (B) (v : B∈C) : ∃ x∈cell D U b i, cell D U c x=B := mem_image.mp v
  choose! f q using ex
  have inj : Set.InjOn f C := by
    intro x X y Y e
    exact (q x X).2.symm.trans ((congrArg (cell D U c) e).trans (q y Y).2)
  change C.card ≤ _
  rw [←card_image_of_injOn inj]
  apply ForestTreeLevels.upper a p r s h l le u I
  · intro x X
    obtain ⟨B,v,rfl⟩ := mem_image.mp X
    exact (q B v).1
  intro x X y Y ne e
  obtain ⟨B,v,rfl⟩ := mem_image.mp X
  obtain ⟨G,w,rfl⟩ := mem_image.mp Y
  have eq : B=G := by
    rw [←(q B v).2,←(q G w).2]
    ext z
    simp only [cell,mem_filter]
    exact ⟨fun ⟨a,g⟩ => ⟨a,fun j d => ForestTreeKey.trans (ForestTreeKey.symm (e j d)) (g j d)⟩,
      fun ⟨a,g⟩ => ⟨a,fun j d => ForestTreeKey.trans (e j d) (g j d)⟩⟩
  exact ne (congrArg f eq)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTreeCard.bounds, #[`ForestTreeLevels.lower,`ForestTreeLevels.upper,
        `ForestTreeCells.full,`Finset.card_image_of_injOn])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestTreeCard
