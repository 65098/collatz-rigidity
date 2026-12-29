import ForestOddEarlyJoint

namespace ForestSplitSpread
open ForestGateFamily Clock24 Finset

theorem lower {n : ℕ} {A : Finset ℕ} {m : ℕ} (h : 2^128≤n)
    (B : 2^(height n/3-87*height n/1000000)<A.card)
    (I : Set.InjOn (fun y => y%2^(height n/3)) A)
    (M : ∀ y∈A,odds y (height n/3)=m) : height n/10≤m := by
  let r := height n/3
  let d := (r-m)/12
  let S := A.image fun y => y%2^r
  have sub : S⊆range (2^r) := by
    intro i H
    obtain ⟨y,_,rfl⟩ := mem_image.mp H
    exact mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))
  have bound : A.card*2^(19*d) ≤ 2^(2*r) := by
    rw [←card_image_of_injOn I,pow_mul 2 2,show (2:ℕ)^2=4 by decide,
      ←ForestOddEarlyCount.weight,←smul_eq_mul,←sum_const]
    apply le_trans _ (sum_le_sum_of_subset sub)
    apply sum_le_sum
    intro i H
    obtain ⟨y,Y,rfl⟩ := mem_image.mp H
    have eq : odds (y%2^r) r=m :=
      (ForestMixedPrefix.prefix (x:=y%2^r) (y:=y) (r:=r) (Nat.mod_mod ..) r le_rfl).1.trans (M y Y)
    change 2^(19*d) ≤ 3^(r-odds (y%2^r) r)
    rw [eq,pow_mul]
    apply (Nat.pow_le_pow_left (show 2^19≤(3:ℕ)^12 by decide) d).trans
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by unfold d;omega)
  have b := (Nat.mul_lt_mul_of_pos_right B (Nat.two_pow_pos (19*d))).trans_le bound
  rw [←pow_add] at b
  have v := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp b
  have := (StripPoolRates.room h).1
  unfold d r at v
  omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestSplitSpread.lower, #[`ForestOddEarlyCount.weight,`ForestMixedPrefix.prefix,
       `Finset.card_image_of_injOn])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestSplitSpread
