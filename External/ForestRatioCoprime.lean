import GuardLinkQuietDen
namespace ForestRatioCoprime
open ForestPoolPairs GuardLinkJumpNetwork GuardLinkJumpBox

theorem cop {n : ℕ} (P : Pair n) (i j : Arm n) :
    IsCoprime (GuardLinkQuietDen.den P j i) (GuardLinkQuietDen.den P i j) := by
  have k : IsCoprime (2:ℤ) 3 := ⟨-1,1,by norm_num⟩
  have same (x : ℤ) (a b : ℕ) : IsCoprime (x^(a-b)) (x^(b-a)) := by
    rcases le_total a b with l|l
    · rw [Nat.sub_eq_zero_of_le l,pow_zero];exact isCoprime_one_left
    · rw [Nat.sub_eq_zero_of_le l,pow_zero];exact isCoprime_one_right
  unfold GuardLinkQuietDen.den
  exact ((same 3 _ _).mul_right k.symm.pow).mul_left (k.pow.mul_right (same 2 _ _))

open Lean in
run_cmd do
  let n := `ForestRatioCoprime.cop
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Classical.choice,`Quot.sound].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`IsCoprime.mul_left,`IsCoprime.mul_right,`IsCoprime.pow] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestRatioCoprime
