import StripSpan

namespace FrameAbsorb

theorem sharp {h B M : ℕ} (l : 2^128≤h) (p : h≤128*64*B)
    (v : 2^(B*64)<256*(h+1)^2*M*(198144*64)^B) : 2^(39*B)<M := by
  have c : 256*(h+1)^2 ≤ 2^B := by
    calc
      _ ≤ 256*(8192*(B+1))^2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = 2^34*(B+1)^2 := by ring
      _ ≤ 2^40*(B+1)^3 := Nat.mul_le_mul (by decide)
        (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide))
      _ ≤ _ := StripSpan.cubic B (by omega)
  have d : (198144*64)^B ≤ 2^(24*B) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  apply Nat.lt_of_mul_lt_mul_right (a:=2^(25*B))
  calc
    _ = 2^(39*B+25*B) := (pow_add _ _ _).symm
    _ ≤ 2^(B*64) := Nat.pow_le_pow_right (by decide) (by omega)
    _ < _ := v
    _ ≤ 2^B*M*2^(24*B) := Nat.mul_le_mul (Nat.mul_le_mul_right _ c) d
    _ = _ := by rw [mul_comm (2^B),mul_assoc,← pow_add,show B+24*B=25*B by omega]

theorem lower {h B M : ℕ} (l : 2^128≤h) (p : h≤128*64*B)
    (v : 2^(B*64)<256*(h+1)^2*M*(198144*64)^B) : 2^(h/256)<M :=
  lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) (sharp l p v)

open Lean in
run_cmd do
  for (n,dep) in #[(`FrameAbsorb.sharp, `StripSpan.cubic),
      (`FrameAbsorb.lower, `FrameAbsorb.sharp)] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end FrameAbsorb
