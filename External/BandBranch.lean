import BandClean
import GuardBloomGrid
import StripLiftCount

namespace BandBranch
open GuardSourceGrid IslandPortSubgrid IslandPortFrameCost DepthEntropy Filter GateTest
open IslandPortMulti Classical GuardBloomWindow GuardBloomRate BandClean CrossScale
open StripLiftCount

variable {E : ℕ → Finset ℕ}

theorem inside {H h w d x : ℕ} (m : x∈rows (clean E H) w d h) : h<H ∧ x∈DepthPool.pool h := by
  have p := (Finset.mem_sdiff.mp (GuardSourceGrid.sub _ _ _ _ m)).1
  refine ⟨?_,GuardBloomWindow.sub H h p⟩
  by_contra l
  simp [clip,l] at p

theorem branch {H h w d x : ℕ} (m : x∈rows (clean E H) w (d+1) h) :
    ∀ r<2^w, ∃ j y, h+w<j ∧ j<H ∧ y∈rows (clean E H) w d j ∧
      y%2^(h+1+w)=x+2^(h+1)*r ∧ Inherits h x y ∧ OrbitWindows.Boundary y := by
  intro r p
  obtain ⟨j,l,y,v,e⟩ := (Finset.mem_filter.mp m).2 r p
  obtain ⟨u,a⟩ := inside v
  have g := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp a).1).1).2
  refine ⟨j,y,l,u,v,e,?_,g.1.1.2⟩
  have z : x+2^(h+1)*(r+2^w*(y/2^(h+1+w)))=y := by
    rw [mul_add,← add_assoc,← mul_assoc,← pow_add,← e,Nat.mod_add_div]
  exact z ▸ inheritAll h x (r+2^w*(y/2^(h+1+w)))

theorem avoid {H h w d x i j t u : ℕ} (m : x∈rows (clean noise H) w d h)
    (l : i≤stop h) (r : j≤stop h) :
    run (x+2^(h+1)*t) i ≠ run (x+2^(h+1)*u+1) j := by
  have a := (inside m).2
  have b := (Finset.mem_sdiff.mp (GuardSourceGrid.sub _ _ _ _ m)).2
  have p := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp a).1).1
  have q : x<2^(h+1) := by
    rw [pow_succ']
    exact Finset.mem_range.mp p.1
  have c : OrbitWindows.Boundary x := p.2.1.1.2
  exact StripLiftCount.avoid q b l r (StripIntercept.never (fun eq => c.2 (eq.mp c.1)) i j)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`BandBranch.inside, #[`GuardBloomWindow.sub, `GuardSourceGrid.sub]),
      (`BandBranch.branch, #[`BandBranch.inside, `GuardSourceGrid.inheritAll]),
      (`BandBranch.avoid, #[`BandBranch.inside, `StripLiftCount.avoid, `StripIntercept.never])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end BandBranch
