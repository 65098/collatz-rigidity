import TreeEntropy
import IslandPortFixed
import FrameAbsorb

namespace TreeGrid
open GuardSourceGrid IslandPortSubgrid IslandPortFrameCost DepthEntropy Filter GateTest
open IslandPortMulti Classical
noncomputable section

def Branches (w d h : ℕ) (S : Finset ℕ) :=
  ∀ x∈S, ∃ y : ℕ → ℕ, ∀ r<2^w, ∃ j, h+w<j ∧ y r∈rows DepthPool.pool w d j ∧
    y r%2^(h+1+w)=x+2^(h+1)*r ∧ Inherits h x (y r) ∧ OrbitWindows.Boundary (y r)

set_option exponentiation.threshold 1200 in
theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) (w d : ℕ) :
    ∃ᶠ h : ℕ in atTop, ∀ L : ℕ, 64≤L → L≤1024 →
      ∃ B D S I J, Grid h L B D S I J ∧ Branches w d h S ∧
        Costly L B (2^((if L=64 then 39 else L-32)*B)) D S I J ∧ Costly L B (2^(h/256)) D S I J := by
  apply ((DepthTree.often bad w (d+1)).and_eventually (eventually_ge_atTop (2^1024))).mono
  rintro h ⟨u,l⟩ L p r
  obtain ⟨_,_,v⟩ := DepthScale.scale l
  have a : L≤DepthScale.width h := by unfold DepthScale.width;omega
  obtain ⟨n,E,T,A,C,s,f⟩ := DepthPacking.buildFrom (sub DepthPool.pool w (d+1) h)
    (L:=L) (by omega) (by omega) (by omega) (a.trans v) u
  obtain ⟨B,D,S,I,J,g,t,q⟩ := IslandPortFrameCost.extract f (by omega) (by omega)
  have c := IslandPortFixed.fixed l p r g q
  refine ⟨B,D,S,I,J,g,fun x e => DepthTree.branch (s (t e)),?_,?_⟩
  · by_cases b : L=64
    · subst L
      rw [if_pos rfl]
      intro Y z
      have k (x : ℕ) : ∃ y : ℕ → ℝ, x∈S → y∈Y ∧ ∀ i<B,
          val D I J x i ∈ Set.Ico (y i) (y i+1/2^64) := by
        by_cases e : x∈S
        · obtain ⟨y,o⟩ := z x e
          exact ⟨y,fun _ => o⟩
        exact ⟨0,fun h => (e h).elim⟩
      choose y k' using k
      exact FrameAbsorb.sharp (by omega) g.2.1
        (q Y y (fun x e => (k' x e).1) (fun x e => (k' x e).2))
    rw [if_neg b]
    exact c
  intro Y z
  apply lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) ?_) (c Y z)
  have i := g.2.1
  rw [mul_assoc] at i
  rw [Nat.sub_mul]
  have := Nat.mul_le_mul_right B p
  omega

theorem sufficient (w d L : ℕ) (p : 64≤L) (r : L≤1024)
    (small : ∀ᶠ h : ℕ in atTop, ∀ B D S I J, Grid h L B D S I J → Branches w d h S →
      ¬Costly L B (2^(h/256)) D S I J) : CollatzGoal.FinalBound := by
  apply CollatzGoal.criterion.mp
  intro x a
  by_contra z
  obtain ⟨h,f,c⟩ := ((forced ⟨x,a,z⟩ w d).and_eventually small).exists
  obtain ⟨B,D,S,I,J,g,b,_,v⟩ := f L p r
  exact c B D S I J g b v

end

open Lean in
run_cmd do
  for (n,deps) in #[
      (`TreeGrid.forced, #[`DepthTree.often, `DepthTree.branch, `DepthScale.scale,
        `DepthPacking.buildFrom, `IslandPortFrameCost.extract, `IslandPortFixed.fixed, `FrameAbsorb.sharp]),
      (`TreeGrid.sufficient, #[`TreeGrid.forced, `CollatzGoal.criterion])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end TreeGrid
