import ForestGridSize
namespace ForestGridRoom
open ForestGateFamily

def cut (n : ℕ) := 25*height n/1000000
def time (n : ℕ) := 481822*height n/100000

theorem room {n : ℕ} (a : 2^128≤n) :
    Fintype.card (ForestSharpEdge.Coord n × Fin (time n+1)) ^ 2 *
      2^(995001*height n/1000000-cut n)*2^(13*height n/1000000) ≤
      2^(ForestGridSize.width n-1) := by
  have size : 100000000*(n+2000)≤height n := by
    rw [height,Nat.le_div_iff_mul_le (by decide : 0<10)]
    have r : 1000≤n := by omega
    clear a
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le r
    ring_nf;omega
  have l : Fintype.card (ForestSharpEdge.Coord n) ≤ 2^(n+2) := by
    unfold ForestSharpEdge.Coord
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,pow_succ]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have t : Fintype.card (Fin (time n+1)) ≤ 2^((n+1)*6) := by
    rw [Fintype.card_fin,pow_mul]
    apply le_trans _ (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le : n+1≤2^(n+1)) 6)
    unfold time height at *
    omega
  rw [Fintype.card_prod]
  have u := Nat.pow_le_pow_left (Nat.mul_le_mul l t) 2
  rw [←pow_add,←pow_mul] at u
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ u))
  rw [←pow_add,←pow_add]
  unfold cut ForestGridSize.width
  exact Nat.pow_le_pow_right (by decide) (by omega)

open Lean in
run_cmd do
  let n := `ForestGridRoom.room
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Classical.choice,`Quot.sound].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`Fintype.card_prod,`Nat.pow_le_pow_left,`Nat.pow_le_pow_right,`ForestGridSize.width] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestGridRoom
