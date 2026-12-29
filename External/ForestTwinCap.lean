import ForestTwinCells

namespace ForestTwinCap
open Finset ForestTwinCells ForestTwinShift

theorem cap {x y k s l a : ℕ} {C:Finset ℕ} {Q:ℕ→ℕ}
    (I:Set.InjOn Q C) (H:∀ b∈C,Q b<2^a)
    (M:∀ b∈C,Meet (x+3^k*Q b) (y+3^k*Q b) s l) :
    C.card ≤ (cells x y s l).card*2^(a-s) := by
  rw [←card_range (2^(a-s)),←card_product]
  apply card_le_card_of_injOn (fun b => (3^k*Q b%2^s,Q b/2^s))
  · intro b B
    refine mem_product.mpr ⟨(ForestTwinCells.mem x y (3^k*Q b) s l).mpr (M b B),mem_range.mpr ?_⟩
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),←pow_add]
    exact (H b B).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  intro b B d D eq
  obtain ⟨v,w⟩ := Prod.mk.inj eq
  have e : Q b%2^s=Q d%2^s :=
    Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow s k (by decide : Nat.Coprime 2 3)) v
  apply I B D
  have t := Nat.mod_add_div (Q b) (2^s)
  rw [e,w,Nat.mod_add_div] at t
  exact t.symm

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTwinCap.cap, #[`ForestTwinCells.mem,`Nat.ModEq.cancel_left_of_coprime,`Finset.card_le_card_of_injOn])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTwinCap
