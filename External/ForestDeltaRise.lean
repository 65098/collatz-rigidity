import ForestDeltaWidth

namespace ForestDeltaRise
open FloorVisits Clock24 ForestDeltaWidth

theorem rise {a x k t p e q : ℕ} {f:ℕ→ℕ} (S:2^t≤8*3^(p+k)) (E:20*p<e)
    (H:∀ w∈({q,q+e}:Finset ℕ),Landing (2^a) (x+3^k*w) (f w) t ∧ odds (x+3^k*w) t=p) :
    (e:ℤ)≤16*delta f e q := by
  obtain ⟨A,B⟩ := H q (by simp)
  obtain ⟨C,D⟩ := H (q+e) (by simp)
  have hi := ForestPairLine.line A B
  have lo : 3^p*(x+3^k*(q+e)) ≤ 2^t*f (q+e) :=
    (Nat.le_add_right _ _).trans (ForestPairLine.lower C D)
  rw [pow_add] at S
  have res : e+16*f q≤16*f (q+e) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos t)
    linarith only [hi,lo,Nat.zero_le (2^t*p),Nat.mul_le_mul_right e S,Nat.mul_le_mul_left (2^t) (show 6*p≤e by omega)]
  unfold delta
  omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestDeltaRise.rise, #[`ForestPairLine.line,`ForestPairLine.lower])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestDeltaRise
