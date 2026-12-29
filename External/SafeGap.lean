import StripSigned

namespace SafeGap
open IslandRestart IslandLadder IslandLadderLog CrossScale Clock24

theorem delay {x y D i j : ℕ} (a : First D x i) (b : First D y j) (l : i≤j) :
    odds y j ≤ odds x j + (j-i+1) := by
  have m : odds x i ≤ odds x j := by
    have t := ChargeLanding.splitOdds x i (j-i)
    rw [Nat.add_sub_of_le l] at t
    omega
  apply (Nat.pow_le_pow_iff_right (by decide : 1<3)).mp
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos D)
  apply b.1.trans
  calc
    2^j = 2^(j-i)*2^i := by rw [← pow_add,Nat.sub_add_cancel l]
    _ ≤ 3^(j-i)*(2*(3^odds x i*2^D)) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (before a)
    _ ≤ 3^(j-i)*(3*(3^odds x j*2^D)) := by gcongr <;> omega
    _ = _ := by rw [pow_add,pow_succ];ring

set_option exponentiation.threshold 1200 in
theorem gap {h x I J : ℕ} (l : 2^1024≤h) (g : StripClockCost.keep h x)
    (p : StripSigned.Safe h x) (a : First (h/8) x I) (b : First (h/8) (x+1) J) :
    max I J ≤ h ∧ min I J + 6*IslandLadderLog.step h ≤ max I J := by
  have t : 2^128≤h := by omega
  have f : ¬badAt h x := fun e => g.1.2 (.inl e)
  have r : ¬badAt h (x+1) := fun e => g.1.2 (.inr e)
  have A := StripSigned.earlier t f a rfl
  have B := StripSigned.earlier t r b rfl
  have d : AdjacentSmall.diff x := fun e => g.1.1.2.2 (e.mp g.1.1.2.1)
  have k : 0<step h := by unfold IslandLadderLog.step; positivity
  refine ⟨by omega,?_⟩
  rcases le_total I J with u|u
  · have S := StripActive.large d (by omega : J≤h) b p.2
    have T := StripSigned.threshold l (StripSigned.floor b)
    have G := StripSigned.baseGap k f u a b B
    have R := delay a b u
    unfold AdjacentSmall.gap at S
    omega
  have S := StripActive.large d (by omega : I≤h) (show First (h/8) (x+0) I from a) p.1
  have T := StripSigned.threshold l (StripSigned.floor a)
  have G := StripSigned.baseGap k r u b a A
  have R := delay b a u
  unfold AdjacentSmall.gap at S
  omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`SafeGap.delay, #[`ChargeLanding.splitOdds, `IslandLadder.before]),
      (`SafeGap.gap, #[`SafeGap.delay, `StripSigned.earlier, `StripActive.large,
        `StripSigned.threshold, `StripSigned.baseGap])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end SafeGap
