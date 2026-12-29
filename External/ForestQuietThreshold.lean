import GuardLinkQuietOrder
namespace ForestQuietThreshold

theorem push {s t : GuardLinkJump.Slot} {u v : ℤ} (r : GuardLinkJump.ratio s t u v)
    (a : 0<u) (b : 0<v) (e : u*s.Y≤v*t.Y) (z : ℤ) (h : s.A*z<s.M*s.Y) :
    t.A*z<t.M*t.Y := by
  apply lt_of_mul_lt_mul_left _ (mul_pos b s.hm).le
  unfold GuardLinkJump.ratio at r
  calc
    v*s.M*(t.A*z) = v*t.A*s.M*z := by ring
    _ = u*t.M*(s.A*z) := by rw [r];ring
    _ < u*t.M*(s.M*s.Y) := mul_lt_mul_of_pos_left h (mul_pos a t.hm)
    _ = s.M*t.M*(u*s.Y) := by ring
    _ ≤ s.M*t.M*(v*t.Y) := mul_le_mul_of_nonneg_left e (mul_pos s.hm t.hm).le
    _ = v*s.M*(t.M*t.Y) := by ring

open Lean in
run_cmd do
  let n := `ForestQuietThreshold.push
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Classical.choice,`Quot.sound].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`GuardLinkJump.ratio,`mul_lt_mul_of_pos_left] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestQuietThreshold
