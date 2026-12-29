import StripSigned

namespace DepthScale
def width (h : ℕ) := 1024*(h.log2+1)
set_option maxRecDepth 4096 in

set_option exponentiation.threshold 1200 in
theorem scale {h : ℕ} (l : 2^1024≤h) :
    0<width h ∧ 128*width h≤h ∧ width h≤StripSigned.K (h/16) := by
  have p : 1024≤h.log2 := (Nat.le_log2 (by omega : h≠0)).mpr l
  have a := (StripSpan.cubic h.log2 (by omega)).trans (Nat.log2_self_le (by omega : h≠0))
  have b : h.log2+1 ≤ (h.log2+1)^3 := by
    simpa using Nat.pow_le_pow_right (Nat.succ_pos h.log2) (by decide : 1≤3)
  unfold width
  refine ⟨by omega,by omega,?_⟩
  let t := h/16
  have f : 2^1020≤t := by unfold t;omega
  have g : 1020≤t.log2 := (Nat.le_log2 (by omega : t≠0)).mpr f
  have c := StripSpan.cubic (t.log2/5) (by omega)
  have r : h.log2≤t.log2+4 := by
    have y := Nat.lt_log2_self (n:=t)
    have u : h<2^(t.log2+1+4) := by rw [pow_add];unfold t at *;omega
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
      ((Nat.log2_self_le (by omega : h≠0)).trans_lt u)
    omega
  have y : t.log2/5+1 ≤ (t.log2/5+1)^3 := by
    simpa using Nat.pow_le_pow_right (Nat.succ_pos (t.log2/5)) (by decide : 1≤3)
  unfold StripSigned.K ActiveWalk.window
  rw [one_mul]
  exact (show 1024*(h.log2+1)≤2^40*(t.log2/5+1)^3 by omega).trans c

set_option exponentiation.threshold 1200 in
theorem absorb {h n M : ℕ} (l : 2^1024≤h) (u : n*width h≤h)
    (v : 2^(h/256) < 256*(h+1)^2 * (M*(h+2)^n)) : 2^(h/1024)<M := by
  by_contra! small
  have s := (scale l).2.1
  have a : h+2 ≤ 2^(h.log2+2) := by
    have := Nat.lt_log2_self (n:=h)
    rw [pow_succ];omega
  have p : 1024≤h.log2 := (Nat.le_log2 (by omega : h≠0)).mpr l
  have b := Nat.mul_le_mul_left n p
  unfold width at s u
  rw [← mul_assoc,mul_comm n 1024,mul_assoc,mul_add,mul_one] at u
  apply (not_le_of_gt v)
  calc
    _ ≤ 2^8*(2^(h.log2+2))^2 * (2^(h/1024)*(2^(h.log2+2))^n) := by
      have e : h+1 ≤ 2^(h.log2+2) := by omega
      change 2^8*(h+1)^2 * (M*(h+2)^n) ≤ _
      gcongr
    _ ≤ _ := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      apply Nat.pow_le_pow_right (by decide : 0<2)
      rw [mul_comm _ n,mul_add]
      omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`DepthScale.scale, #[`StripSpan.cubic]),
      (`DepthScale.absorb, #[`DepthScale.scale])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end DepthScale
