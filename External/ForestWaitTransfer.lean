import ForestWaitTail

namespace ForestWaitTransfer
open ForestGateFamily Clock24 Finset ForestOddTight

theorem transfer {n j : ℕ} {V:Finset ℕ} {Q:ℕ→ℕ} (h:2^128≤n) (J:j≤45*height n/100)
    (I:Set.InjOn Q V) (H:∀ b∈V,Q b<2^gate n) (x k:ℕ) :
    (V.filter fun b=>2*odds (x+3^k*Q b) j+height n/25<j).card≤2^(gate n-200*height n/1000000) := by
  let S := V.filter fun b=>2*odds (x+3^k*Q b) j+height n/25<j
  let B := (range (2^j)).filter fun a=>2*odds a j+height n/25<j
  change S.card ≤ _
  rcases S.eq_empty_or_nonempty with E|⟨z,Z⟩
  · simp [E]
  have l := (mem_filter.mp Z).2
  have size := (StripPoolRates.room h).1
  have m : j≤gate n := by unfold gate IslandPortRatioRelayTop.top; omega
  have c : S.card ≤ (B ×ˢ range (2^(gate n-j))).card := by
    apply card_le_card_of_injOn (fun b => ((x+3^k*Q b)%2^j,Q b/2^j))
    · intro b M
      obtain ⟨Y,P⟩ := mem_filter.mp M
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),?_⟩,
        mem_range.mpr ?_⟩
      · have a := (ForestMixedPrefix.prefix (x:=(x+3^k*Q b)%2^j) (y:=x+3^k*Q b)
          (r:=j) (Nat.mod_mod ..) j le_rfl).1
        simpa only [a] using P
      · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),←pow_add,Nat.sub_add_cancel m]
        exact H b Y
    intro b M d N eq
    obtain ⟨a,q⟩ := Prod.mk.inj eq
    have r : Q b%2^j=Q d%2^j :=
      Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow j k (by decide : Nat.Coprime 2 3))
        (Nat.ModEq.add_left_cancel' x a)
    apply I (mem_filter.mp M).1 (mem_filter.mp N).1
    have t := Nat.mod_add_div (Q b) (2^j)
    rw [r,q,Nat.mod_add_div] at t
    exact t.symm
  rw [card_product,card_range] at c
  apply (c.trans (Nat.mul_le_mul_right _ (ForestWaitTail.tail h J))).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestWaitTransfer.transfer, #[`ForestWaitTail.tail,`ForestMixedPrefix.prefix,`Nat.ModEq.cancel_left_of_coprime])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestWaitTransfer
