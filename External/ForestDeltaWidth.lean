import ForestPairLine

namespace ForestDeltaWidth
open FloorVisits Clock24

def delta (f : ℕ→ℕ) (e q : ℕ) : ℤ := (f (q+e):ℤ) - f q

theorem width {a x k t p e q v : ℕ} {f:ℕ→ℕ}
    (H:∀ w∈({q,q+e,v,v+e}:Finset ℕ),Landing (2^a) (x+3^k*w) (f w) t ∧ odds (x+3^k*w) t=p) :
    3*(delta f e q-delta f e v)≤2*(p:ℤ) := by
  have hi (w) (I : w∈({q,q+e,v,v+e}:Finset ℕ)) :=
    ForestPairLine.line (H w I).1 (H w I).2
  have lo (w) (I : w∈({q,q+e,v,v+e}:Finset ℕ)) :
      3^p*(x+3^k*w) ≤ 2^t*f w :=
    (Nat.le_add_right _ _).trans (ForestPairLine.lower (H w I).1 (H w I).2)
  have cost : 3*(f (q+e)+f v) ≤ 2*p+3*(f q+f (v+e)) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos t)
    linarith only [hi (q+e) (by simp),hi v (by simp),lo q (by simp),lo (v+e) (by simp)]
  unfold delta
  omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestDeltaWidth.width, #[`ForestPairLine.line,`ForestPairLine.lower])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestDeltaWidth
