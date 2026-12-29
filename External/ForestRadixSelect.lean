import ForestRadixWeight
import ForestRadixPrice

namespace ForestRadixSelect
open ForestGateFamily ForestSharpEdge ForestRadixWeight Finset Classical

theorem select {n b c : ℕ} (a : 2^128≤n) (gap : b+35*height n/1000000≤c)
    (u : c≤IslandPortRatioRelayTop.top n) {S : Finset ℕ}
    (big : 2^(c-(b+35*height n/1000000))<S.card)
    (F : Coord n → ℕ → ℕ) (k : ℕ) (e : k=ForestTernarySync.exponent n b c)
    (inj : ∀ j,Set.InjOn (fun i => F j i%3^k) S) :
    ∃ V⊆S,S.card<2*V.card ∧ ∀ i∈V,∀ j,misses S (F j) k (F j i%3^k)<120*height n/1000000 := by
  let m := 120*height n/1000000
  let B := fun j => S.filter fun i => m≤misses S (F j) k (F j i%3^k)
  let W := univ.biUnion B
  have fee (j : Coord n) : (B j).card*cost k m≤2^k*3^k := by
    let f := fun i => F j i%3^k
    have sub : B j ⊆ S := filter_subset ..
    have H := mass S (F j) k
    unfold ForestRadixLift.levels at H
    rw [sum_image (inj j)] at H
    apply le_trans _ H
    rw [←smul_eq_mul,←sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))
    exact sum_le_sum fun i I => ForestRadixWeight.mono (mem_filter.mp I).2
      (ForestRadixWeight.le S (F j) k (f i))
  have bound : W.card*cost k m ≤ Fintype.card (Coord n)*2^k*3^k := by
    apply (Nat.mul_le_mul_right _ (card_biUnion_le (s:=univ) (t:=B))).trans
    rw [sum_mul]
    apply (sum_le_sum fun j _ => fee j).trans
    rw [sum_const,smul_eq_mul,card_univ,mul_assoc]
  have small : W.card*2<S.card := by
    apply Nat.lt_of_mul_lt_mul_right (a:=cost k m)
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_right 2 bound).trans_lt
      ((ForestRadixPrice.price a gap u k e).trans_le (Nat.mul_le_mul_right _ big.le))
  refine ⟨S \ W,sdiff_subset,?_,?_⟩
  · have := card_le_card_sdiff_add_card (s:=S) (t:=W)
    omega
  intro i I j
  obtain ⟨v,w⟩ := mem_sdiff.mp I
  exact lt_of_not_ge fun z => w (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨v,z⟩⟩)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestRadixSelect.select, #[`ForestRadixWeight.mass,`ForestRadixWeight.mono,
        `ForestRadixWeight.le,`ForestRadixPrice.price])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestRadixSelect
