import ForestTernarySync

namespace ForestTernarySpread
open Finset ForestGateFamily ForestTernarySync

-- Keep the same contextual assumptions as the synchronized layer.
theorem many {n b c k : ℕ} (a : 2^128≤n) (gap : b+35*height n/1000000≤c)
    {S : Finset ℕ} (big : 2^(c-(b+35*height n/1000000))<S.card)
    (f : ℕ → ℕ) (inj : Set.InjOn (fun i => f i%3^exponent n b c) S)
    (l : k≤exponent n b c) :
    2^(c-(b+35*height n/1000000)) <
      (S.image (fun i => f i%3^k)).card * 3^(exponent n b c-k) := by
  have _layer := And.intro a gap
  let m := exponent n b c
  let z := fun i => f i%3^m
  let F := fun i => (f i%3^k,z i/3^k)
  let T := S.image (fun i => f i%3^k) ×ˢ range (3^(m-k))
  have sub : S.image F ⊆ T := by
    intro x X
    obtain ⟨i,I,rfl⟩ := mem_image.mp X
    refine mem_product.mpr ⟨mem_image_of_mem _ I,mem_range.mpr ?_⟩
    change z i/3^k < 3^(m-k)
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0<3^k)).mpr
    rw [←pow_add,Nat.sub_add_cancel l]
    exact Nat.mod_lt _ (by positivity)
  have eq (i) : z i%3^k=f i%3^k := Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 l)
  have v : Set.InjOn F S := by
    intro i I j J e
    have r : f i%3^k=f j%3^k := congrArg Prod.fst e
    have q : z i/3^k=z j/3^k := congrArg Prod.snd e
    have p := Nat.mod_add_div (z i) (3^k)
    rw [eq,r,←eq j,q,Nat.mod_add_div] at p
    exact inj I J p.symm
  have h := card_le_card sub
  rw [card_image_of_injOn v] at h
  simpa only [T,card_product,card_range,m] using big.trans_le h

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTernarySpread.many, #[`Nat.mod_mod_of_dvd,`Nat.mod_add_div,`Finset.card_image_of_injOn])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestTernarySpread
