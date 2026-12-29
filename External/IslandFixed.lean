import ActiveSeries
import IslandJoint
import IslandFinite
import IslandTripleSeries
import Proofs.IslandHeight

namespace IslandFixed
open GateTest IslandJoint GuardRunStack

theorem small (K : ℕ) : Summable (IslandEscape.activeRate (fun _ => K)) :=
  ActiveWalk.shiftedFixed K

theorem jointWide (bad : ∃ x, 0 < x ∧ ¬Converges x)
    (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (room : ∀ h, M h ≤ 2^(h/4)) (K : ℕ) :
    ¬Summable (rate (fun h t => joint M Z h t ∧ IslandGap.Wide K h t)) :=
  IslandJoint.wide bad M Z room _ (small K)

theorem finite (bad : ∃ x, 0 < x ∧ ¬Converges x) (K C H : ℕ) :
    ∃ h ≥ H, ∀ d : ℕ, C*2^h < h^2*IslandFinite.count K h d :=
  IslandFinite.widePeaks bad _ (small K) C H

theorem separate {M : ℕ → ℕ} {Z : ℕ → ℕ → ℕ} {h t K : ℕ} (p : joint M Z h t ∧ IslandGap.Wide K h t)
    (l : 32 ≤ t) :
    IslandTripleSeries.Triple t ∧
    ∀ r i j : ℕ, r+i+j ≤ K →
      IslandHeight.Separated r (CrossScale.run (2*t) (h+1+i)) (CrossScale.run (2*t+1) (h+1+j)) ∧
      IslandHeight.Separated r (CrossScale.run (2*t+2) (h+1+i)) (CrossScale.run (2*t+1) (h+1+j)) := by
  have q : base h t := p.1.1.1.1.1.1.1.1
  exact ⟨IslandTripleSeries.lift l q.2, fun _ _ _ b => IslandHeight.height p.2 q.1 b⟩

open Lean in
run_cmd do
  let env ← getEnv
  for (n, deps) in #[(
      `IslandFixed.small, #[`ActiveWalk.shiftedFixed]),
      (`IslandFixed.jointWide, #[`IslandJoint.wide, `IslandFixed.small]),
      (`IslandFixed.finite, #[`IslandFinite.widePeaks, `IslandFixed.small]),
      (`IslandFixed.separate, #[`IslandTripleSeries.lift, `IslandHeight.height])] do
    let some ci := env.find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do
        throwError "Missing dependency {dep} for {n}"
    logInfo m!"Checked {n} {axs}"

end IslandFixed
