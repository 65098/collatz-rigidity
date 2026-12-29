import ForestQuietForced
import IslandPortRatioLimit

namespace ForestQuietClock
open ForestGateFamily GuardPackShape GuardDualTable CrossScale Clock24 Finset

theorem arm {n h x t : ℕ} (a : 2^128≤n) (s : (n+1)^6+1 ≤ h)
    (f : ¬IslandLadderMass.exceptional h x)
    (u : 3^odds x t*2^h ≤ 2^t*2^height n) : base n < t := by
  have z : odds x t + h ≤ t + height n := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    rw [pow_add,pow_add]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2≤3) _)).trans u
  have b := Nat.le_self_pow (by decide : 6≠0) (n+1)
  unfold height at z
  unfold IslandLadderMass.exceptional at f
  obtain ⟨i,p,y,r⟩ := IslandLadder.ladder f 250 (by omega)
  have e := IslandPortOddFloor.length (k:=250*(h/2048))
    (show IslandRestart.First 0 x 0 by simp [IslandRestart.First,IslandRestart.Hit,odds])
    (by simpa using p : IslandRestart.First (0+250*(h/2048)) x i)
  have m := IslandPortOddFloor.mono (x:=x) (show i≤t by omega)
  unfold base
  omega

theorem long {n : ℕ} (a : 2^128≤n) {D : GuardDualTable.Data n}
    (p : GuardDualTable.Ok D) (j : Fin (n+1)) :
    GuardPackShape.base n < D.m j ∧ GuardPackShape.base n < D.t j := by
  classical
  obtain ⟨⟨s,_⟩,u,_⟩ := p.2 j
  exact ⟨arm a s (mem_filter.mp (mem_filter.mp u).1).2 (ForestCoreSlope.left a p j).2,
    arm a s (mem_filter.mp u).2 (ForestCoreSlope.right a p j).2⟩

open Lean in
run_cmd do
  for (n, deps) in #[
      (`ForestQuietClock.arm, #[`IslandLadder.ladder, `IslandPortOddFloor.length, `IslandPortOddFloor.mono]),
      (`ForestQuietClock.long, #[`ForestQuietClock.arm, `ForestCoreSlope.left, `ForestCoreSlope.right])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestQuietClock
