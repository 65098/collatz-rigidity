import ForestSharpGroups

namespace ForestReverseRoom
open ForestGateFamily

def cost (n r : ℕ) := Fintype.card (ForestSharpEdge.Coord n × Fin (height n+2*r+1))*(417*2^r)

theorem room {n r : ℕ} (a : 2^128≤n) (b : r≤7909*height n/10000) :
    (2*cost n r+1)*2^(7909*height n/10000-r)<2^(791*height n/1000) := by
  have size : 1000000*(n+100)≤height n := by
    rw [height,Nat.le_div_iff_mul_le (by decide : 0<10)]
    have u : 1000≤n := by omega
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le u
    ring_nf;omega
  have l : Fintype.card (Fin (n+1) × Bool) ≤ 2^(n+2) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,pow_succ]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have t : Fintype.card (Fin (height n+2*r+1)) ≤ 2^((n+1)*6) := by
    rw [Fintype.card_fin,pow_mul]
    apply le_trans _ (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=n+1)).le 6)
    unfold height at *
    omega
  have u := Nat.mul_le_mul_right (417*2^r) (Nat.mul_le_mul l t)
  rw [←pow_add, mul_left_comm (2^(n+2+(n+1)*6)) 417, ←pow_add] at u
  have v : 2*cost n r+1 ≤ 2^(n+2+(n+1)*6+r+10) := by
    rw [cost,Fintype.card_prod,pow_add,show (2:ℕ)^10=1024 by decide]
    have := Nat.two_pow_pos (n+2+(n+1)*6+r)
    apply le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 u) 1)
    omega
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ v)
  rw [←pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestReverseRoom.room, #[`Fintype.card_prod,`Nat.lt_two_pow_self,`Nat.pow_lt_pow_right])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestReverseRoom
