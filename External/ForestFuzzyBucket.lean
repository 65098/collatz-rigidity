import StripFuzzyExtra

namespace ForestFuzzyBucket
open GuardDualTable ForestGateFamily StripFuzzyClosed StripFuzzyExtra StripFuzzySpan
open ForestLateScale Finset Classical

theorem cluster {n : ℕ} {S : Finset ℕ} {D : ℕ → Data n}
    (a : 2^128≤n) (g : Closed S D) (r : Fin (n+1)) :
    ∃ W⊆S, 2^(46*height n/100-2)≤W.card ∧ ∀ i∈W, ∀ l∈W,
      Around ((D i).z r) ((D l).z r) (reach n) := by
  let d := cut n (last n)
  let T := range (2^d)
  let B := fun b => S.filter fun i => ((D i).z r-1)/reach n=b
  have p : 0<reach n := Nat.two_pow_pos _
  have e : 2^d * reach n = 2^height n := by
    unfold reach StripFuzzyBand.radius
    rw [← pow_add]
    congr 1
    unfold d cut last
    omega
  have sub : S⊆T.biUnion B := by
    intro i u
    have h := ((data g u).2 r).2.2.1.2.1
    exact mem_biUnion.mpr ⟨_,mem_range.mpr ((Nat.div_lt_iff_lt_mul p).mpr
      (by rw [e]; have := Nat.two_pow_pos (height n); omega)),mem_filter.mpr ⟨u,rfl⟩⟩
  obtain ⟨b,v,w⟩ := exists_max_image T (fun t => (B t).card)
    ⟨0,mem_range.mpr (Nat.two_pow_pos _)⟩
  have h : 2^(97*height n/100)≤S.card := g.1.1.1.1.1.1.2.2
  have z := Nat.pow_le_pow_left (show 2≤n+1 by omega) 6
  have m : 2^d*2^(46*height n/100-2) ≤ 2^(97*height n/100) := by
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold d cut last height
    omega
  refine ⟨B b,filter_subset _ _,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
    apply (m.trans h).trans
    apply ((card_le_card sub).trans card_biUnion_le).trans
    simpa only [T,card_range,smul_eq_mul] using sum_le_card_nsmul T (fun t => (B t).card) _ w
  intro i u l t
  have q := (mem_filter.mp u).2.trans (mem_filter.mp t).2.symm
  have x := Nat.mod_add_div ((D i).z r-1) (reach n)
  rw [q] at x
  have y := Nat.mod_add_div ((D l).z r-1) (reach n)
  have := Nat.mod_lt ((D i).z r-1) p
  have := Nat.mod_lt ((D l).z r-1) p
  unfold Around
  omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestFuzzyBucket.cluster, #[`StripFuzzyExtra.data,`Finset.exists_max_image,
        `Finset.card_biUnion_le,`Finset.sum_le_card_nsmul,`Nat.mod_add_div])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestFuzzyBucket
