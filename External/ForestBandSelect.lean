import ForestBandTail

namespace ForestBandSelect
open ForestGateFamily Clock24 CrossScale Finset ForestOddTight ForestBandTail IslandPortRatioFutureScale

theorem select {n u : ℕ} {V : Finset ℕ} (h : 2^128≤n) (U : u≤5*height n)
    (B : 2^(gate n-87*height n/1000000)<V.card) (x y : ℕ→ℕ)
    (X : ∀ b∈V,run (x b) u=b) (Y : ∀ b∈V,run (y b) u=b) :
    ∃ S⊆V,2^(gate n-88*height n/1000000)<S.card ∧
      ∀ b∈S,∀ i≤u,run (x b) i∉Bad n ∧ run (y b) i∉Bad n := by
  let m := u+1
  let bad := fun (a : ℕ→ℕ) j => V.filter fun b=>run (a b) j∈Bad n
  have single (a : ℕ→ℕ) (H:∀ b∈V,run (a b) u=b) (j : ℕ) (J:j∈range m) :
      (bad a j).card≤2^(gate n-100*height n/1000000) := by
    have l := Nat.le_of_lt_succ (mem_range.mp J : j<u+1)
    apply le_trans _ (ForestBandTail.tail h)
    apply card_le_card_of_injOn (fun b => run (a b) j)
    · exact fun b M => (mem_filter.mp M).2
    intro b M d N eq
    have r := congrArg (fun z => run z (u-j)) eq
    simpa only [←shifted,Nat.add_sub_of_le l,H b (mem_filter.mp M).1,H d (mem_filter.mp N).1] using r
  let loss := fun a => (range m).biUnion (bad a)
  obtain ⟨c,v,_⟩ := scale h
  have e : 8≤E n := by unfold E;omega
  have cost (a : ℕ→ℕ) (H:∀ b∈V,run (a b) u=b) : (loss a).card ≤ 2^(gate n-88*height n/1000000) := by
    apply le_trans (card_biUnion_le ..)
    calc
      _ ≤ ∑ _j∈range m,2^(gate n-100*height n/1000000) :=
        sum_le_sum (single a H)
      _ = m*2^(gate n-100*height n/1000000) := by simp
      _ ≤ _ := by
        apply (Nat.mul_le_mul_right _ ((show m≤5*height n+1 by unfold m;omega).trans v)).trans
        rw [←pow_add]
        exact Nat.pow_le_pow_right (by decide) (by unfold gate IslandPortRatioRelayTop.top;omega)
  have g : 2^2*2^(gate n-88*height n/1000000)≤2^(gate n-87*height n/1000000) := by
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold gate IslandPortRatioRelayTop.top;omega)
  refine ⟨V \ (loss x ∪ loss y),sdiff_subset,?_,?_⟩
  · have := card_union_le (loss x) (loss y)
    have := le_card_sdiff (t:=V) (s:=loss x ∪ loss y)
    have := cost x X
    have := cost y Y
    omega
  intro b bS
  obtain ⟨bV,t⟩ := mem_sdiff.mp bS
  intro i I
  have J := mem_range.mpr (Nat.lt_succ_of_le I)
  exact ⟨fun l=>t (mem_union_left _ (mem_biUnion.mpr ⟨i,J,mem_filter.mpr ⟨bV,l⟩⟩)),
    fun l=>t (mem_union_right _ (mem_biUnion.mpr ⟨i,J,mem_filter.mpr ⟨bV,l⟩⟩))⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestBandSelect.select, #[`ForestBandTail.tail,`ForestOddTight.scale,`Finset.card_biUnion_le])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestBandSelect
