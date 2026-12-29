import ForestPhaseUniform
import ForestPhaseBox

namespace ForestPhaseGap
open Clock24 CrossScale FloorVisits

theorem gap {r u p k i j q a b : ℕ} (R:r≤u) (I:i<2^r) (J:j<2^r)
    (L:Landing (2^a) (i+2^r*q) b u) (Y:Landing (2^a) (j+2^r*q) b u)
    (P:odds (i+2^r*q) u=p) (F:odds (j+2^r*q) u=p)
    (M:odds (i+2^r*q) r=k) (N:odds (j+2^r*q) r=k) :
    Nat.dist (run (i+2^r*q) r) (run (j+2^r*q) r)=Nat.dist (run i r) (run j r) ∧
    3*(3^(p-k)*Nat.dist (run i r) (run j r)+(3^(p-k)-2^(p-k)))≤2^(u-r)*(p-k) := by
  have step (x : ℕ) (X:x<2^r) (A : Landing (2^a) (x+2^r*q) b u)
      (E : odds (x+2^r*q) u=p) (K : odds (x+2^r*q) r=k) :
      run (x+2^r*q) r=run x r+3^k*q ∧
      3^(p-k)*(run x r+3^k*q)+(3^(p-k)-2^(p-k))≤2^(u-r)*b ∧
      3*(2^(u-r)*b)≤3*(3^(p-k)*(run x r+3^k*q))+2^(u-r)*(p-k) := by
    have sh := DeepFork.shadow ((x+2^r*q)%2^r) q r
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt X] at sh
    obtain ⟨v,h⟩ := FloorVisits.label (r:=0) A R
    rw [E,K] at h
    have e : odds (run (x+2^r*q) r) (u-r)=p-k := by omega
    have l := ForestPairLine.lower v e
    have g := ForestPairLine.line v e
    have eq := sh.2
    rw [←sh.1,K] at eq
    rw [eq] at l g
    exact ⟨eq,l,g⟩
  obtain ⟨d,l,g⟩ := step i I L P M
  obtain ⟨f,y,t⟩ := step j J Y F N
  rw [d,f]
  unfold Nat.dist
  rw [mul_add (3^(p-k)),Nat.mul_sub (3^(p-k)),Nat.mul_sub (3^(p-k))]
  simp only [mul_add] at l g y t
  omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestPhaseGap.gap, #[`DeepFork.shadow,`FloorVisits.label,`ForestPairLine.lower,`ForestPairLine.line])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestPhaseGap
