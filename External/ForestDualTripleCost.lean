import ForestDualRows

namespace ForestDualTripleCost
open ForestDualGate ForestGatePacking ForestGateFamily IslandPortDigitAfter

theorem margin {n : ℕ} (a : 2^128≤n) :
    (n+1)^6/40 + 8 * clock ((n+2)^6) ≤ bits n := by
  obtain ⟨_,_,_,p,_⟩ := IslandPortGateLists.scale a ForestDualRows.last
  have t := Nat.le_self_pow (by decide : 6≠0) (n+1)
  unfold bits IslandPortGateNormal.lower height
  unfold extra at *
  omega

theorem rows {n : ℕ} (a : 2^128≤n) :
    2^(bits n - 8*clock ((n+2)^6)) ≤ tight n / (1+(6*(n+2)^6+1)*2*4) := by
  obtain ⟨_,_,_,_,_,u,l⟩ := IslandPortGateLists.scale a ForestDualRows.last
  have b := margin a
  let k := clock ((n+2)^6)
  have fee : 1+(6*(n+2)^6+1)*2*4 ≤ 2^(k+k) := by
    rw [pow_add]
    apply le_trans _ (Nat.mul_le_mul u (show 48≤2^k by unfold k; omega))
    omega
  rw [Nat.le_div_iff_mul_le (by positivity)]
  apply le_trans (Nat.mul_le_mul_left _ fee)
  rw [← pow_add]
  apply le_trans _ (ForestDualRows.rows a)
  apply Nat.pow_le_pow_right (by decide)
  unfold ForestDualRows.remaining k
  omega

theorem bound {n : ℕ} (a : 2^128≤n) :
    copies n ≤ tight n / (1+(6*(n+2)^6+1)*2*4) := by
  apply le_trans _ (rows a)
  apply Nat.pow_le_pow_right (by decide)
  have := margin a
  omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestDualTripleCost.margin, #[`IslandPortGateLists.scale]),
      (`ForestDualTripleCost.rows, #[`ForestDualTripleCost.margin, `ForestDualRows.rows]),
      (`ForestDualTripleCost.bound, #[`ForestDualTripleCost.rows, `ForestDualTripleCost.margin])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestDualTripleCost
