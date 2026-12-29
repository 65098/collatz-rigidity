import ForestPairDecode
namespace ForestPairProfile
open CrossScale Finset

theorem profile {u p : ℕ} {S:Finset ℕ}
    (eq:∀ x∈S,∀ y∈S,(x%2^u=y%2^u ↔ run x u%3^p=run y u%3^p)) :
    (S.image fun x=>x%2^u).card=(S.image fun x=>run x u%3^p).card := by
  have side (f g : ℕ → ℕ) (h : ∀ x∈S,∀ y∈S,g x=g y → f x=f y) :
      (S.image f).card≤(S.image g).card := by
    have pick : ∀ i∈S.image f,∃ x∈S,f x=i := fun _ I => mem_image.mp I
    choose! R H E using pick
    apply card_le_card_of_injOn (fun i => g (R i))
    · exact fun i I => mem_image_of_mem _ (H i I)
    intro i I j J e
    exact (E i I).symm.trans ((h _ (H i I) _ (H j J) e).trans (E j J))
  exact le_antisymm (side _ _ fun x X y Y => (eq x X y Y).mpr)
    (side _ _ fun x X y Y => (eq x X y Y).mp)

theorem lower {u c : ℕ} {S : Finset ℕ} (H:∀ x∈S,x≤2^c) :
    S.card ≤ (S.image fun x=>x%2^u).card*(2^c/2^u+1) := by
  rw [←card_range (2^c/2^u+1),←card_product]
  apply card_le_card_of_injOn (fun i => (i%2^u,i/2^u))
  · exact fun i I => mem_product.mpr ⟨mem_image_of_mem _ I,mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (H i I)))⟩
  intro i _ j _ e
  obtain ⟨r,q⟩ := Prod.mk.inj e
  have t := Nat.mod_add_div i (2^u)
  rw [r,q,Nat.mod_add_div] at t
  exact t.symm

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestPairProfile.profile, #[`Finset.card_le_card_of_injOn,`Finset.mem_image]),
      (`ForestPairProfile.lower, #[`Finset.card_le_card_of_injOn,`Nat.mod_add_div])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestPairProfile
