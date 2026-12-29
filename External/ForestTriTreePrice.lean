import ForestTreeJoint

namespace ForestTriTreePrice
open ForestGateFamily ForestOddTight

def depth (n:ℕ) := Nat.log 3 (2^gate n)+1

theorem bounds (n : ℕ) :
    2^gate n<3^depth n ∧ 3^depth n≤3*2^gate n ∧ gate n<2*depth n := by
  have h : 2^gate n<3^depth n := Nat.lt_pow_succ_log_self (by decide : 1<3) _
  refine ⟨h,?_,?_⟩
  · unfold depth
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 3 (by positivity))
  · apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    rw [pow_mul]
    exact h.trans_le (Nat.pow_le_pow_left (by decide) _)

theorem price {n : ℕ} (h:2^128≤n) :
    let j:=depth n
    let b:=400*height n/1000000
    6^j≤2^(gate n-184*height n/1000000)*(3^b*2^(j-b)) := by
  intro j b
  have size := (StripPoolRates.room h).1
  obtain ⟨_,u,v⟩ := bounds n
  have l : b≤j := by
    unfold j b
    unfold gate IslandPortRatioRelayTop.top at v
    omega
  have a : 2^(b/2)*2^b ≤ 3^b := by
    have w := Nat.pow_le_pow_left (show 2*2^2 ≤ (3:ℕ)^2 by decide) (b/2)
    rw [mul_pow,←pow_mul,←pow_mul] at w
    have z := Nat.mul_le_mul w (Nat.pow_le_pow_left (by decide : 2≤3) (b-2*(b/2)))
    rw [mul_assoc,←pow_add,←pow_add 3,show 2*(b/2)+(b-2*(b/2))=b by omega] at z
    exact z
  have g : 3^j ≤ 2^(gate n-184*height n/1000000)*2^(b/2) := by
    apply u.trans
    apply le_trans (Nat.mul_le_mul_right _ (show 3≤(2:ℕ)^2 by decide))
    rw [←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold b;omega)
  rw [show (6:ℕ)=3*2 by decide,mul_pow]
  apply (Nat.mul_le_mul_right _ g).trans
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  have w := Nat.mul_le_mul_right (2^(j-b)) a
  rwa [mul_assoc,←pow_add,Nat.add_sub_of_le l] at w

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTriTreePrice.bounds, #[`Nat.lt_pow_succ_log_self,`Nat.pow_log_le_self]),
      (`ForestTriTreePrice.price, #[`ForestTriTreePrice.bounds,`StripPoolRates.room])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTriTreePrice
