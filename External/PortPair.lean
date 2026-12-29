import IslandLadderPort
import SparseFilter
import TurnSeries

namespace PortPair
open CrossScale GateTest OrbitWindows GuardRunStack IslandLadderLog PrimitiveRoots WordCover

def exceptional (h x : ℕ) : Prop := badAt h x ∨ badAt h (x+1)

def limit (h : ℕ) : ℕ := 2^(7*step h)+6*h

theorem paid : Summable (rate exceptional) := by
  apply Summable.of_nonneg_of_le (fun h => by unfold rate; positivity) _
    (IslandLadderLog.paid.add IslandLadderPort.shiftPaid)
  intro h
  simp only [rate, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Nat.cast_add]
  apply Nat.cast_le.mpr
  apply le_trans (GuardRunPack.split (exceptional h) (badAt h) _)
  apply Nat.add_le_add_left
  unfold tally
  apply HubVariance.mono
  intro x _
  by_cases p : exceptional h x ∧ ¬badAt h x
  · have q := Or.resolve_left p.1 p.2
    simp [bit,p,q]
  · simp [bit,p]

theorem retain (P : ℕ → ℕ → Prop) (d : ¬Summable (rate P)) :
    ¬Summable (rate (fun h x => P h x ∧ ¬exceptional h x)) :=
  SparseFilter.remove P exceptional d paid

/-- Each arm can use its own clock. -/
theorem descend {h x : ℕ} (u : x+1 ≤ 2^(h+1)) (g : ¬exceptional h x) :
    ∃ i ≤ 6*h, ∃ j ≤ 6*h, run x i ≤ limit h ∧ run (x+1) j ≤ limit h := by
  have p : 0 < step h := by unfold step; positivity
  obtain ⟨i,a,b⟩ := IslandLadderLog.descend p (Nat.le_of_succ_le u) (fun e => g (.inl e))
  obtain ⟨j,c,d⟩ := IslandLadderLog.descend p u (fun e => g (.inr e))
  exact ⟨i,a,j,c,b,d⟩

def Witness (h x : ℕ) : Prop :=
  ∃ i ≤ 6*h, ∃ j ≤ 6*h, run x i ≤ limit h ∧ run (x+1) j ≤ limit h ∧
    Converges (run x i) ∧ ¬Converges (run (x+1) j)

theorem boundary {h x : ℕ} (u : x+1 ≤ 2^(h+1)) (g : ¬exceptional h x)
    (b : Boundary x) : Witness h x := by
  obtain ⟨i,p,j,q,l,r⟩ := descend u g
  exact ⟨i,p,j,q,l,r,(reach x i).mp b.1,fun e => b.2 ((reach (x+1) j).mpr e)⟩

/-- The divergent mass counts original boundaries, without asserting
that distinct boundaries produce distinct small outputs. -/
theorem survives (bad : ∃ x, 0 < x ∧ ¬Converges x) :
    ¬Summable (rate (fun h x => (2^h ≤ x ∧ Boundary x) ∧ ¬exceptional h x ∧ Witness h x)) := by
  intro s
  apply retain (fun h x => 2^h ≤ x ∧ Boundary x) (TurnSeries.not_summable bad)
  apply Summable.of_nonneg_of_le (fun h => by unfold rate; positivity) _ s
  intro h
  unfold rate
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  unfold tally
  apply HubVariance.mono
  intro x hx
  by_cases p : (2^h ≤ x ∧ Boundary x) ∧ ¬exceptional h x
  · have w := boundary (by rw [pow_succ']; exact hx : x+1 ≤ 2^(h+1)) p.2 p.1.2
    simp [bit,p.1.1,p.1.2,p.2,w]
  · simp [bit,p]

open Lean in
run_cmd do
  for (n,deps) in #[
      (`PortPair.paid, #[`IslandLadderLog.paid, `IslandLadderPort.shiftPaid]),
      (`PortPair.retain, #[`SparseFilter.remove, `PortPair.paid]),
      (`PortPair.descend, #[`IslandLadderLog.descend]),
      (`PortPair.boundary, #[`PortPair.descend, `WordCover.reach]),
      (`PortPair.survives, #[`TurnSeries.not_summable, `PortPair.retain, `PortPair.boundary])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end PortPair
