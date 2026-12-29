import ForestSharpRate
namespace ForestSharpGraphRoom
open ForestGateFamily

def cost (n : ℕ) := Fintype.card ((Fin (n+1) × Bool) × Fin (height n+1))

theorem room {n : ℕ} (a : 2^128≤n) :
    (2*cost n+1)*2^(7909*height n/10000)<2^(791*height n/1000) := by
  have size : 1000000*(n+100)≤height n := by
    rw [height,Nat.le_div_iff_mul_le (by decide : 0<10)]
    have r : 1000≤n := by omega
    clear a
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le r
    ring_nf;omega
  have u : height n+1 ≤ 2^((n+1)*6) := by
    rw [pow_mul]
    have l := Nat.pow_le_pow_left (Nat.lt_two_pow_self.le : n+1≤2^(n+1)) 6
    have : 0<(n+1)^6 := by positivity
    unfold height;omega
  have v : cost n ≤ 2^(n+2+(n+1)*6) := by
    unfold cost
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
      Fintype.card_fin,pow_add,pow_succ]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le) u
  have w : 2*cost n+1 ≤ 2^(n+2+(n+1)*6+2) := by
    rw [pow_add,show (2:ℕ)^2=4 by decide]
    have := Nat.two_pow_pos (n+2+(n+1)*6)
    omega
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ w)
  rw [←pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

open Lean in
run_cmd do
  let n := `ForestSharpGraphRoom.room
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Classical.choice,`Quot.sound].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`Fintype.card_prod,`Nat.pow_lt_pow_right,`Nat.pow_le_pow_left] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestSharpGraphRoom
