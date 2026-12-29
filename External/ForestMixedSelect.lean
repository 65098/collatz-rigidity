import ForestMixedMass
import ForestMixedPrice

namespace ForestMixedSelect
open ForestGateFamily ForestSharpEdge ForestRadixWeight Finset Classical
open ForestMixedPrice ForestMixedMass

-- As in ForestRadixSelect, charge each exceptional set before taking the union.
theorem select {n b c : ℕ} (a : 2^128≤n) (gap : b+35*height n/1000000≤c)
    (u : c≤IslandPortRatioRelayTop.top n) {S : Finset ℕ}
    (big : 2^(c-(b+35*height n/1000000))<S.card)
    (F : Coord n → ℕ → ℕ)
    (inj : ∀ j,∀ r≤c-b,Set.InjOn (fun i => F j i%(2^r*3^depth n b c r)) S) :
    ∃ V⊆S,S.card<2*V.card ∧ ∀ i∈V,∀ j,∀ r≤c-b,
      penalty S (F j) r (depth n b c r) i<120*height n/1000000 := by
  let m := 120*height n/1000000
  let P := Coord n × Fin (c-b+1)
  let B := fun j : P => S.filter fun i =>
    m≤penalty S (F j.1) j.2.val (depth n b c j.2.val) i
  let W := univ.biUnion B
  have fee (j : P) : Fintype.card P*(B j).card*2<S.card := by
    let r := j.2.val
    let k := depth n b c r
    have l : r≤c-b := Nat.le_of_lt_succ j.2.isLt
    have h : (B j).card*cost k m≤2^r*(2^k*3^k) := by
      have sub : B j ⊆ S := filter_subset ..
      apply le_trans _ (ForestMixedMass.mass S (F j.1) r k (inj j.1 r l))
      rw [←smul_eq_mul,←sum_const]
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))
      exact sum_le_sum fun i I => ForestRadixWeight.mono (mem_filter.mp I).2
        (ForestRadixWeight.le _ _ _ _)
    have card : Fintype.card P ≤ Fintype.card (Coord n)*(height n+1) := by
      unfold P
      rw [Fintype.card_prod,Fintype.card_fin]
      apply Nat.mul_le_mul_left
      unfold IslandPortRatioRelayTop.top at u
      omega
    apply Nat.lt_of_mul_lt_mul_right (a:=cost k m)
    rw [mul_right_comm, mul_assoc (Fintype.card P)]
    apply (Nat.mul_le_mul_right 2 (Nat.mul_le_mul card h)).trans_lt
    rw [←mul_assoc _ (2^r)]
    exact (price a gap u l k rfl).trans_le (Nat.mul_le_mul_right _ big.le)
  have small : W.card*2<S.card := by
    obtain ⟨j,_,z⟩ := exists_max_image (univ : Finset P) (fun i => (B i).card) univ_nonempty
    have bound : W.card ≤ Fintype.card P*(B j).card := by
      apply card_biUnion_le.trans
      exact (sum_le_card_nsmul _ _ _ z).trans (by rw [card_univ,smul_eq_mul])
    exact (Nat.mul_le_mul_right 2 bound).trans_lt (fee j)
  refine ⟨S \ W,sdiff_subset,?_,?_⟩
  · have := card_le_card_sdiff_add_card (s:=S) (t:=W)
    omega
  intro i I j r l
  obtain ⟨v,w⟩ := mem_sdiff.mp I
  exact lt_of_not_ge fun z => w (mem_biUnion.mpr
    ⟨(j,⟨r,Nat.lt_succ_of_le l⟩),mem_univ _,mem_filter.mpr ⟨v,z⟩⟩)

open Lean in
run_cmd do
  let n := `ForestMixedSelect.select
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestMixedMass.mass,`ForestRadixWeight.mono,`ForestRadixWeight.le,
      `ForestMixedPrice.price,`Finset.card_biUnion_le] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestMixedSelect
