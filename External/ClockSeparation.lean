import ClockProfile
import ClockBox
import TripleWall

namespace ClockSeparation
open GuardRunStack ClockProfile Filter CrossScale

def spaced (P : ℕ → ℕ → Prop) (h t : ℕ) := P h t ∧ TripleWall.good h t

theorem both {a b : ℕ} (l : 4*b < a) :
    ∃ C : ℕ → ℕ, Tendsto C atTop atTop ∧
      ∀ (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ), (∀ h, M h ≤ 2^(h/4)) →
        ¬Summable (rate (spaced (control a b M Z C))) ∧
        ((∃ x, 0 < x ∧ ¬GateTest.Converges x) →
          ¬Summable (rate (spaced (profile a b M Z C)))) := by
  obtain ⟨C,g,p⟩ := ClockProfile.both l
  refine ⟨C,g,?_⟩
  intro M Z room
  exact ⟨TripleWall.retain _ (p M Z room).1,
    fun bad => TripleWall.retain _ ((p M Z room).2 bad)⟩

/-- Both adjacent edges, with the two clocks chosen independently. -/
theorem distances {a b M Z C h t i j}
    (p : spaced (control a b M Z C) h t ∨ spaced (profile a b M Z C) h t)
    (l : 128 ≤ h+1) (u : i ≤ h+1) (v : j ≤ h+1)
    (s : h+1 ≤ i + IslandPower.threshold a b h)
    (w : h+1 ≤ j + IslandPower.threshold a b h) :
    2^((h+1)/3) < ClockSpread.gap (run (2*t) i) (run (2*t+1) j) ∧
    2^((h+1)/3) < ClockSpread.gap (run (2*t+1) i) (run (2*t+2) j) := by
  have r : 2^h ≤ t ∧ IslandGap.Wide (IslandPower.threshold a b h) h t ∧ TripleWall.good h t := by
    rcases p with p | p
    · have e := EightControl.pattern p.1.1.1.1
      exact ⟨e.1,e.2.1,p.2⟩
    · have e := TenJoint.unpack p.1.1.1.1
      exact ⟨e.1.1,e.2,p.2⟩
  have x : 2^(h+1) ≤ 2*t := by rw [pow_succ']; exact Nat.mul_le_mul_left _ r.1
  exact ⟨ClockBox.box l x r.2.2.1 r.2.1.1 u v s w,
    ClockBox.box l (x.trans (Nat.le_succ _)) r.2.2.2 r.2.1.2 u v s w⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ClockSeparation.both, #[`ClockProfile.both, `TripleWall.retain]),
      (`ClockSeparation.distances, #[`EightControl.pattern, `TenJoint.unpack,
        `ClockBox.box, `TripleWall.good])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ClockSeparation
