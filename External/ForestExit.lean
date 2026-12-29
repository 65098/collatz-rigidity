import ForestMassGrid

namespace ForestExit
open ForestMassGrid ForestReturn GuardBloomBands IslandPortSubgrid GateTest Filter
open GuardSourceBloom
noncomputable section

def cheap (C : ℝ) (w h x : ℕ) :=
  ∃ r<2^w, ∀ H, volume DepthPool.pool (h+w) (x+2^(h+1)*r) H ≤ C

def eligible (C : ℝ) (w h x : ℕ) :=
  ¬cheap C w h x ∧
  (∃ r<2^GuardRankNormal.width h, ¬Ext DepthPool.pool (GuardRankNormal.width h) r h x) ∧
  ∀ W≥ForestSparse.span h, (h.log2+1)*(ForestPairs.hits h W x).card < 2^W

theorem sufficient {C : ℝ} (c : 0≤C) (w L : ℕ) (l : 64≤L) (r : L≤1024)
    (a : ∃ᶠ k in atTop, ∀ h, edge k≤h → h<edge (k+1) → ∀ B D S I J,
      Grid h L B D S I J → (∀ x∈S, eligible C w h x) → ForestProfile.Menu L B D S I J) :
    CollatzGoal.FinalBound := by
  apply CollatzGoal.criterion.mp
  intro x p
  by_contra n
  obtain ⟨k,f,u,v⟩ := (a.and_eventually ((forced ⟨x,p,n⟩ c w).and
    (eventually_ge_atTop (2^128)))).exists
  obtain ⟨h,b,d,t⟩ := u
  obtain ⟨B,D,S,I,J,g,s,z,q⟩ := t L l r
  apply q
  apply f h b d B D S I J g
  intro y e
  refine ⟨?_,short (s e) ((v.trans (grow.id_le k)).trans b),(node (s e)).2⟩
  rintro ⟨i,j,m⟩
  obtain ⟨H,o⟩ := z y e i j
  exact o.not_ge (m H)
end

open Lean in
run_cmd do
  let n := `ForestExit.sufficient
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {axs}"
  for dep in #[`ForestMassGrid.forced, `ForestMassGrid.short, `ForestMassGrid.node, `CollatzGoal.criterion] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestExit
