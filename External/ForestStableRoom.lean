import ForestStableRate
namespace ForestStableRoom
open ForestGateFamily

theorem room {n : ℕ} (a : 2^128≤n) :
    Fintype.card (Fin (n+1) × Bool)*2^(2013*height n/10000)*2^(height n/10000) ≤
      2^(2015*height n/10000) := by
  have size : 1000000*(n+100)≤height n := by
    rw [height,Nat.le_div_iff_mul_le (by decide : 0<10)]
    have r : 1000≤n := by omega
    clear a
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le r
    ring_nf;omega
  have l : Fintype.card (Fin (n+1) × Bool) ≤ 2^(n+2) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,pow_succ]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ l))
  rw [←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

open Lean in
run_cmd do
  let n := `ForestStableRoom.room
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Classical.choice,`Quot.sound].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`Fintype.card_prod,`Nat.lt_two_pow_self,`Nat.pow_le_pow_right] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestStableRoom
