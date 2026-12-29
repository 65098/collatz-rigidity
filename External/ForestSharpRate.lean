import ForestStableRoom
namespace ForestSharpRate
open ForestGateFamily

set_option maxRecDepth 8000 in
theorem budget {n t : ℕ} (a : 2^128≤n) (b : 200*t≤199*height n) :
    t * 2^((207519*t+2*height n)/1000000+1054) <
      2^(201490*height n/1000000)*(StripPreSpan.tol n+1) := by
  have size : 100000000*(n+2000)≤height n := by
    rw [height,Nat.le_div_iff_mul_le (by decide : 0<10)]
    have r : 1000≤n := by omega
    clear a
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le r
    ring_nf;omega
  have l : t≤2^((n+1)*6) := by
    rw [pow_mul]
    apply le_trans (show t≤height n by omega)
    exact (Nat.div_le_self _ _).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 6)
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ l)
  apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_left
    (Nat.lt_succ_self (StripPreSpan.tol n)) (Nat.two_pow_pos _))
  unfold StripPreSpan.tol StripPreSpan.g
  rw [←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

open Lean in
run_cmd do
  let n := `ForestSharpRate.budget
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Classical.choice,`Quot.sound].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`StripPreSpan.tol,`Nat.pow_le_pow_left,`Nat.pow_le_pow_right] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

theorem room {n : ℕ} (a : 2^128≤n) :
    Fintype.card (Fin (n+1) × Bool)*2^(201490*height n/1000000)*2^(8*height n/1000000) ≤
      2^(2015*height n/10000) := by
  have size : 100000000*(n+2000)≤height n := by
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
  let n := `ForestSharpRate.room
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Classical.choice,`Quot.sound].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`Fintype.card_prod,`Nat.lt_two_pow_self,`Nat.pow_le_pow_right] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

theorem wide {n : ℕ} (a : 2^128≤n) :
    Fintype.card ((Fin (n+1) × Bool) × Fin (199*height n/200+1)) ^ 2 *2^(201490*height n/1000000)*2^(8*height n/1000000) ≤
      2^(2015*height n/10000) := by
  have size : 100000000*(n+2000)≤height n := by
    rw [height,Nat.le_div_iff_mul_le (by decide : 0<10)]
    have r : 1000≤n := by omega
    clear a
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le r
    ring_nf;omega
  have l : Fintype.card (Fin (n+1) × Bool) ≤ 2^(n+2) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,pow_succ]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have t : Fintype.card (Fin (199*height n/200+1)) ≤ 2^((n+1)*6) := by
    rw [Fintype.card_fin,pow_mul]
    apply le_trans (show 199*height n/200+1≤height n by omega)
    exact (Nat.div_le_self _ _).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 6)
  rw [Fintype.card_prod]
  have u := Nat.pow_le_pow_left (Nat.mul_le_mul l t) 2
  rw [←pow_add,←pow_mul] at u
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ u))
  rw [←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

open Lean in
run_cmd do
  let n := `ForestSharpRate.wide
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Classical.choice,`Quot.sound].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`Fintype.card_prod,`Nat.lt_two_pow_self,`Nat.pow_le_pow_right] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestSharpRate
