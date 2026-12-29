import ForestWaitTransfer
import ForestWaitMeet

namespace ForestWaitChoose
open ForestGateFamily Clock24 Finset ForestOddTight ForestWaitMeet IslandPortRatioFutureScale

theorem select {n : ℕ} {V:Finset ℕ} {Q:ℕ→ℕ} (h:2^128≤n)
    (B:2^(gate n-86*height n/1000000)<V.card) (I:Set.InjOn Q V)
    (H:∀ b∈V,Q b<2^gate n) (x y k:ℕ) :
    ∃ S⊆V,2^(gate n-87*height n/1000000)<S.card ∧
      ∀ b∈S,Good n (x+3^k*Q b) ∧ Good n (y+3^k*Q b) := by
  let m := 45*height n/100
  let bad := fun a j => V.filter fun b=>2*odds (a+3^k*Q b) j+height n/25<j
  let loss := fun a => (range m).biUnion (bad a)
  obtain ⟨c,v,_⟩ := scale h
  have e : 8≤E n := by unfold E;omega
  have cost (a : ℕ) : (loss a).card ≤ 2^(gate n-87*height n/1000000) := by
    apply le_trans (card_biUnion_le ..)
    calc
      _ ≤ ∑ _j∈range m,2^(gate n-200*height n/1000000) :=
        sum_le_sum fun j J => ForestWaitTransfer.transfer h (mem_range.mp J).le I H a k
      _ = m*2^(gate n-200*height n/1000000) := by simp
      _ ≤ _ := by
        apply (Nat.mul_le_mul_right _ ((show m≤5*height n+1 by unfold m;omega).trans v)).trans
        rw [←pow_add]
        exact Nat.pow_le_pow_right (by decide) (by unfold gate IslandPortRatioRelayTop.top;omega)
  have g : 2^2*2^(gate n-87*height n/1000000)≤2^(gate n-86*height n/1000000) := by
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold gate IslandPortRatioRelayTop.top;omega)
  have safe (a b) (bV:b∈V) (t:b∉loss a) : Good n (a+3^k*Q b) := by
    intro j J
    exact le_of_not_gt fun l => t (mem_biUnion.mpr ⟨j,mem_range.mpr J,mem_filter.mpr ⟨bV,l⟩⟩)
  refine ⟨V \ (loss x ∪ loss y),sdiff_subset,?_,?_⟩
  · have := card_union_le (loss x) (loss y)
    have := le_card_sdiff (t:=V) (s:=loss x ∪ loss y)
    have := cost x
    have := cost y
    omega
  intro b bS
  obtain ⟨bV,t⟩ := mem_sdiff.mp bS
  exact ⟨safe x b bV (fun l=>t (mem_union_left _ l)),safe y b bV (fun l=>t (mem_union_right _ l))⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestWaitChoose.select, #[`ForestWaitTransfer.transfer,`ForestOddTight.scale,`Finset.card_biUnion_le])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestWaitChoose
