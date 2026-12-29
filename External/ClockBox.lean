import GuardClockWall
import IslandHeight

namespace ClockBox
open Clock24 CrossScale ChargeLanding GuardClockWall

private theorem mono (x : ℕ) {i n : ℕ} (l : i ≤ n) : odds x i ≤ odds x n := by
  have t := splitOdds x i (n-i)
  rw [Nat.add_sub_of_le l] at t
  omega

theorem unequal {n x K i : ℕ} (g : K<AdjacentSmall.gap x n) (u : i ≤ n) (s : n ≤ i + K) :
    odds x i ≠ odds (x+1) i := by
  have a := IslandHeight.remain x i n u
  have b := IslandHeight.remain (x+1) i n u
  have c := mono x u
  have d := mono (x+1) u
  unfold AdjacentSmall.gap at g
  omega

theorem same {n x K : ℕ} (a : 128≤n) (l : 2^n≤x) (p : Both n x)
    (g : K<AdjacentSmall.gap x n) {i : ℕ} (u : i ≤ n) (s : n ≤ i + K) :
    2^(n/3)<ClockSpread.gap (run x i) (run (x+1) i) := by
  have reg : n ≤ 2*odds x n+n/128 :=
    Nat.le_of_not_gt fun v => p.1 ⟨n,le_rfl,Or.inr v⟩
  have scale := Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : n/3 + 3 ≤ odds x n)
  rw [pow_add] at scale
  have big : 2≤x :=
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤n)).trans l
  by_contra! b
  unfold ClockSpread.gap at b
  have c : IslandHeight.Close x i (2^(n/3)) := by unfold IslandHeight.Close; omega
  have d := IslandHeight.cost l big u c (unequal g u s)
  have := Nat.two_pow_pos (n/3)
  omega

theorem box {n x K : ℕ} (a : 128≤n) (l : 2^n≤x) (p : Both n x)
    (g : K<AdjacentSmall.gap x n) {i j : ℕ} (u : i ≤ n) (v : j ≤ n) (s : n ≤ i + K) (t : n ≤ j + K) :
    2^(n/3)<ClockSpread.gap (run x i) (run (x+1) j) := by
  by_cases e : i=j
  · subst j
    exact same a l p g u s
  exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0<2) (by omega : n/3≤n/2))
    (wall a l p (by omega) (by omega) e)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ClockBox.unequal, #[`IslandHeight.remain, ``mono]),
      (`ClockBox.same, #[`ClockBox.unequal, `IslandHeight.cost]),
      (`ClockBox.box, #[`ClockBox.same, `GuardClockWall.wall])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ClockBox
