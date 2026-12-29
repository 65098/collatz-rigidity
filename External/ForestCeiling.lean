import ForestThin

namespace ForestCeiling
open GuardBloomWindow GuardSourceGrid GuardSourceTower GuardSourceBloom Filter DepthPool

private theorem finite {s : Finset ℕ} {P : ℕ → ℕ → Prop}
    (p : ∀ x ∈ s, ∀ᶠ H in atTop, P x H) :
    ∀ᶠ H in atTop, ∀ x ∈ s, P x H := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    filter_upwards [p a (by simp),ih (fun x hx => p x (by simp [hx]))] with H u v x hx
    rcases Finset.mem_insert.mp hx with rfl|r
    · exact u
    exact v x r

theorem stable (w d h : ℕ) :
    ∀ᶠ H in atTop, rows (clip H) w d h = rows pool w d h := by
  classical
  induction d generalizing h with
  | zero =>
    filter_upwards [eventually_gt_atTop h] with H a
    simp [rows,clip,a]
  | succ d ih =>
    have ext (x : ℕ) (hx : x ∈ rows pool w (d+1) h) :
        ∀ᶠ H in atTop, x ∈ rows (clip H) w (d+1) h := by
      obtain ⟨u,v⟩ := Finset.mem_filter.mp hx
      have f (r : ℕ) (hr : r ∈ Finset.range (2^w)) :
          ∀ᶠ H in atTop, Ext (rows (clip H) w d) w r h x := by
        obtain ⟨j,l,y,g,e⟩ := v r (Finset.mem_range.mp hr)
        filter_upwards [ih j] with H t
        exact ⟨j,l,y,t.symm ▸ g,e⟩
      filter_upwards [ih h,finite f] with H q t
      exact Finset.mem_filter.mpr ⟨q.symm ▸ u,fun r hr => t r (Finset.mem_range.mpr hr)⟩
    filter_upwards [finite ext] with H q
    refine Finset.Subset.antisymm ?_ q
    exact GuardBloomWindow.wide (fun k => (GuardBloomWindow.sub H k).trans (GuardBloomCost.fitsPool k))
      (GuardBloomWindow.sub H) le_rfl h

theorem ceiling (w d : ℕ → ℕ) :
    ∃ H : ℕ → ℕ, ∀ h, rows (clip (H h)) (w h) (d h) h = rows pool (w h) (d h) h := by
  exact Classical.axiomOfChoice fun h => (stable (w h) (d h) h).exists

theorem quartic :
    Summable (mass (fun h => rows pool ((h+1)^4) 1 h)) := by
  obtain ⟨H,e⟩ := ceiling (fun h => (h+1)^4) (fun _ => 1)
  rw [← funext e]
  exact ForestThin.quartic H (fun _ => 0)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestCeiling.stable, #[``finite, `GuardBloomWindow.wide]),
      (`ForestCeiling.ceiling, #[`ForestCeiling.stable]),
      (`ForestCeiling.quartic, #[`ForestCeiling.ceiling, `ForestThin.quartic])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestCeiling
