import StripPoolInverse
namespace ForestSuffixOrder
open GuardDualFuture ForestGateFamily GuardDualTable StripPoolAfter StripPoolClock
open StripNearTest StripPreSpan StripPoolCharge FloorVisits CrossScale Clock24 StripPoolInverse
variable {n x y z v t u p q : ℕ}

/-- Close sources from separated batches cannot reverse their cumulative odd-count
order during the common part of the two post-landing windows. -/
theorem persist (a : 2^128≤n) (S : Strong n z v) (Z : z∈shell n) (V : v∈shell n)
    (l : Landing (2^height n) x z t) (m : Landing (2^height n) y v u)
    (b : t≤M n) (c : u≤M n) (same : t+p=u+q)
    (close : Close (4*prec n) x y)
    (lt : odds x t+odds z p < odds y u+odds v q)
    (d : ℕ) (e : p+d≤early n) (f : q+d≤early n) :
    odds x t+odds z (p+d) < odds y u+odds v (q+d) := by
  induction d with
  | zero => exact lt
  | succ d ih =>
    have prev := ih (by omega) (by omega)
    have ne := mismatch a S Z V l m (admitted a b e) (admitted a c f) (by omega) close
    rw [←Nat.add_assoc p d 1,←Nat.add_assoc q d 1, odds, odds] at ne ⊢
    omega
open Lean in
run_cmd do
  let n := `ForestSuffixOrder.persist
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`StripPoolInverse.mismatch, `StripPoolInverse.admitted] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestSuffixOrder
