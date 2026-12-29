import ForestPairAllowance
import ForestPairClasses

namespace ForestPairCompare
open ForestGateFamily ForestOddTight ForestPairClasses CrossScale Clock24

theorem compare {n u p k d M z : ℕ} {W : Finset ℕ} (h : 2^128≤n)
    (B : 2^(height n/3+gate n-40*height n/1000000)<2*W.card)
    (L : ∀ x∈W,run x u≤2^gate n ∧ odds x u=p)
    (K : k<p) (early : d<35*height n/100) (lo : height n/10≤k)
    (small : M≤2^(12*height n/100)+1)
    (P:p≤5*height n) (D:height n/3≤d) (U:d≤u)
    (thin:2*(2^(u-height n/3)*(5*height n+1))≤3^p) :
    2^(u-d)*(p-k)≤4*(classes u p z d k M).card := by
  have c := ForestPairAllowance.allowance h B L K early lo small
  unfold classes
  rw [ForestPairExact.exactCount (ForestPairShell.small P D U thin)]
  omega

theorem base {n u p k M z : ℕ} {W : Finset ℕ} (h : 2^128≤n)
    (B : 2^(height n/3+gate n-40*height n/1000000)<2*W.card)
    (L : ∀ x∈W,run x u≤2^gate n ∧ odds x u=p)
    (K : k<p) (lo : height n/10≤k)
    (small : M≤2^(12*height n/100)+1)
    (P:p≤5*height n) (U:height n/3≤u)
    (thin:2*(2^(u-height n/3)*(5*height n+1))≤3^p) :
    2*(2^(u-height n/3)*(5*height n+1)) ≤
      8*(5*height n+1)*(classes u p z (height n/3) k M).card := by
  have size := (StripPoolRates.room h).1
  have c := compare (z:=z) h B L K (d:=height n/3) (by omega) lo small P le_rfl U thin
  have b := (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt K)).trans c
  apply (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (5*height n+1) b)).trans
  exact le_of_eq (by ring)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestPairCompare.compare, #[`ForestPairAllowance.allowance,`ForestPairExact.exactCount,`ForestPairShell.small]),
      (`ForestPairCompare.base, #[`ForestPairCompare.compare,`StripPoolRates.room])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestPairCompare
