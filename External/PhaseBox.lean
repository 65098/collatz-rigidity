import MatchingCluster
import PhaseDensity

namespace PhaseBox
open PhaseDensity

def width (h : ℕ) := 8*h*denom h

theorem room {h : ℕ} (l : 2^128 ≤ h) : h*denom h ≤ 2^(h/2) := by
  have s := StripSpan.small l
  have c : PhaseMatching.count h ≤ h+1 := by unfold PhaseMatching.count; omega
  have d : denom h ≤ (h+1)^3 := by
    rw [denom, pow_succ' (h+1) 2]
    exact Nat.mul_le_mul_right _ c
  have q : (h+1)^3 ≤ 2^(h/4) := by
    have t := Nat.pow_le_pow_left (show h+1 ≤ 4*(h/4+1) by omega) 3
    rw [mul_pow] at t
    exact t.trans ((Nat.mul_le_mul_right _ (by decide : 4^3 ≤ (2:ℕ)^40)).trans
      (StripSpan.cubic (h/4) (by omega)))
  have p : h ≤ (h+1)^3 := by
    have t := Nat.pow_le_pow_right (Nat.succ_pos h) (by decide : 1 ≤ 3)
    rw [pow_one] at t
    exact (Nat.le_succ h).trans t
  apply (Nat.mul_le_mul (p.trans q) (d.trans q)).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem narrow {h : ℕ} {S : Finset (ℕ × ℕ)} (l : 2^128 ≤ h)
    (m : PhaseMatching.Single h S) (d : 2^(h/2) < denom h*S.card) :
    ∃ R : Finset (ℕ × ℕ), R ⊆ S ∧ h < R.card ∧
      ∀ x ∈ R, ∀ y ∈ R, x.1 < y.1+width h := by
  let A := 2^(h/2)
  let M := h*denom h
  let B := A/M
  have dp : 0 < denom h := by unfold denom PhaseMatching.count; positivity
  have hp : 0 < h := by omega
  have mp : 0 < M := Nat.mul_pos hp dp
  have g : M ≤ A := room l
  have v : B*M ≤ A := Nat.div_mul_le_self _ _
  have w : M ≤ B*M := Nat.le_mul_of_pos_left M (Nat.div_pos g mp)
  have u : A < M + B*M := by
    have z := Nat.mod_add_div A M
    rw [Nat.mul_comm M] at z
    have := Nat.mod_lt A mp
    change A < M+A/M*M
    omega
  apply MatchingCluster.cluster (B:=B) (D:=width h) (StripSpan.half l).1 m.1 (Nat.mul_pos (Nat.mul_pos (by decide : 0<8) hp) dp)
  · rw [pow_add,show B*width h = 8*(B*M) by unfold width M; ring]
    change A*4 ≤ 8*(B*M)
    omega
  · apply Nat.lt_of_mul_lt_mul_left (a:=denom h)
    rw [show denom h*(B*h) = B*M by unfold M; ring]
    exact v.trans_lt d

open Lean in
run_cmd do
  for (n,deps) in #[
      (`PhaseBox.room, #[`StripSpan.cubic, `StripSpan.small]),
      (`PhaseBox.narrow, #[`PhaseBox.room, `MatchingCluster.cluster, `StripSpan.half])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end PhaseBox
