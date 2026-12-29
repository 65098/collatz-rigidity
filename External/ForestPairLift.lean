import ForestPairThin

namespace ForestPairLift
open Finset ForestGateFamily

theorem lift {V : Finset ℕ} {a p : ℕ} (h:∀ x∈V,x≤2^a) :
    V.card≤(V.image fun w=>w%3^p).card*(2^a/3^p+1) := by
  let F := fun x : ℕ => (x%3^p,x/3^p)
  have sub : V.image F ⊆ (V.image fun w=>w%3^p) ×ˢ range (2^a/3^p+1) := by
    intro x X
    obtain ⟨i,I,rfl⟩ := mem_image.mp X
    exact mem_product.mpr ⟨mem_image_of_mem _ I,mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (h i I)))⟩
  have inj : Set.InjOn F V := by
    intro i _ j _ e
    have r : i%3^p=j%3^p := congrArg Prod.fst e
    have q : i/3^p=j/3^p := congrArg Prod.snd e
    have t := Nat.mod_add_div i (3^p)
    rw [r,q,Nat.mod_add_div] at t
    exact t.symm
  simpa only [card_image_of_injOn inj,card_product,card_range] using card_le_card sub

theorem bound {V : Finset ℕ} {n a p : ℕ} (h:∀ x∈V,x≤2^a)
    (s:2^(height n/2000000)*(V.image fun w=>w%3^p).card≤3^p)
    (b:3^p≤2^a) : 2^(height n/2000000)*V.card≤2*2^a := by
  apply (Nat.mul_le_mul_left _ (lift (p:=p) h)).trans
  rw [←mul_assoc]
  apply (Nat.mul_le_mul_right _ s).trans
  rw [mul_add,mul_one]
  have := Nat.mul_div_le (2^a) (3^p)
  omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestPairLift.lift, #[`Nat.mod_add_div,`Finset.card_image_of_injOn]),
      (`ForestPairLift.bound, #[`ForestPairLift.lift,`Nat.mul_div_le])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestPairLift
