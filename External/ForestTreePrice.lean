import ForestBranchResult

namespace ForestTreePrice
open ForestGateFamily ForestOddTight

theorem price {n : ℕ} (h:2^128≤n) :
    let a:=gate n
    let j:=(a+3)/4
    let b:=2000*height n/1000000
    240^j ≤ 2^(a-182*height n/1000000)*(16^b*15^(j-b)) := by
  intro a j b
  have size := (scale h).1
  unfold IslandPortRatioFutureScale.E at size
  have bj : b≤j := by unfold b j a gate IslandPortRatioRelayTop.top; omega
  let q := b/43
  have fact : 2^(4*q)*15^b ≤ 16^b := by
    have v := Nat.pow_le_pow_left (show 2^4*15^43≤(16:ℕ)^43 by decide +kernel) q
    rw [mul_pow,←pow_mul,←pow_mul,←pow_mul] at v
    have c : 43*q+(b-43*q)=b := Nat.add_sub_of_le (by unfold q;omega)
    have e := Nat.mul_le_mul v (Nat.pow_le_pow_left (by decide : 15≤16) (b-43*q))
    rwa [mul_assoc,←pow_add,←pow_add,c] at e
  have bound : 4*j≤a-182*height n/1000000+4*q := by unfold j q b; omega
  calc
    240^j = 2^(4*j)*(15^b*15^(j-b)) := by
      rw [←pow_add,Nat.add_sub_of_le bj,pow_mul,←mul_pow]
      rfl
    _ ≤ 2^(a-182*height n/1000000+4*q)*(15^b*15^(j-b)) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) bound)
    _ ≤ _ := by
      rw [pow_add,mul_assoc,←mul_assoc (2^(4*q))]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ fact)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTreePrice.price, #[`ForestOddTight.scale,`Nat.pow_le_pow_left,`Nat.pow_le_pow_right])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTreePrice
