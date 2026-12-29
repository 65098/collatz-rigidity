import ForestBranchResidue

namespace ForestBranchDepth
open ForestBranchFrame ForestBranchResidue Finset

theorem depth {j a t : ℕ} (J:j≤a) (F:Frame) :
    (residues a t F).card≤(residues j t F).card*2^(a-j) := by
  have p : 0<(2:ℤ)^a := by positivity
  have b : 0<(2:ℤ)^j := by positivity
  have nn (x : ℤ) (X:x∈residues a t F) : 0≤x/2^j := by
    obtain ⟨v,_,rfl⟩ := mem_image.mp X
    exact Int.ediv_nonneg (Int.emod_nonneg v p.ne') b.le
  rw [←card_range (2^(a-j)),←card_product]
  apply card_le_card_of_injOn (fun x : ℤ => (x%2^j,(x/2^j).toNat))
  · intro x X
    obtain ⟨v,V,rfl⟩ := mem_image.mp X
    refine mem_product.mpr ⟨mem_image.mpr ⟨v,V,(Int.emod_emod_of_dvd v (pow_dvd_pow 2 J)).symm⟩,
      mem_range.mpr ?_⟩
    have h : v%2^a/2^j<(2:ℤ)^(a-j) := by
      rw [Int.ediv_lt_iff_lt_mul b,←pow_add,Nat.sub_add_cancel J]
      exact Int.emod_lt_of_pos v p
    have g : (0:ℤ)<2^(a-j) := by positivity
    exact_mod_cast (show (↑(v%2^a/2^j).toNat:ℤ)<2^(a-j) by omega)
  intro x X y Y eq
  obtain ⟨u,w⟩ := Prod.mk.inj eq
  have z : x/2^j=y/2^j := by have := nn x X;have := nn y Y;omega
  have e := Int.emod_add_mul_ediv x (2^j)
  rw [u,z,Int.emod_add_mul_ediv] at e
  exact e.symm

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestBranchDepth.depth, #[`Int.emod_emod_of_dvd,`Int.emod_add_mul_ediv,`Finset.card_le_card_of_injOn])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestBranchDepth
