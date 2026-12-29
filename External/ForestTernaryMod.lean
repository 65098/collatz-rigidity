import ForestTreeResult
namespace ForestTernaryMod
open CrossScale ForestGateFamily

theorem primitive {x y t : ℕ} (ne : x≠y) (e : run x t=run y t) : run x t%3≠0 := by
  induction t with
  | zero => exact (ne e).elim
  | succ t ih =>
    intro h
    rw [run] at h
    rw [run,run] at e
    apply ih (unique_back rfl e.symm (by omega))
    unfold T at h
    split at h <;> omega

theorem separate {x y w m : ℕ} (ne : x≠y) (h : x<y+w) (g : y<x+w) (b : w≤m) :
    x%m≠y%m := by
  intro eq
  have X := Nat.mod_add_div x m
  have Y := Nat.mod_add_div y m
  rcases lt_trichotomy (x/m) (y/m) with l|l|l
  · have v := Nat.mul_le_mul_left m (Nat.succ_le_of_lt l)
    rw [Nat.mul_succ] at v
    omega
  · rw [l] at X;omega
  · have v := Nat.mul_le_mul_left m (Nat.succ_le_of_lt l)
    rw [Nat.mul_succ] at v
    omega

theorem width {n b c : ℕ} (a : 2^128≤n) (l : b≤c) :
    2^(c+2-b)*(5*height n+1) ≤ 3^(53*(c-b+height n/1000000)/84+53) := by
  have size : 100000000*(n+2000)≤height n := by
    rw [height,Nat.le_div_iff_mul_le (by decide : 0<10)]
    have r : 1000≤n := by omega
    clear a
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le r
    ring_nf;omega
  have v : 5*height n+1 ≤ 2^((n+1)*6) := by
    rw [pow_mul]
    apply le_trans _ (Nat.pow_le_pow_left (Nat.lt_two_pow_self.le : n+1≤2^(n+1)) 6)
    unfold height at *
    omega
  let k := (c-b+height n/1000000)/84+1
  calc
    _ ≤ 2^(c+2-b)*2^((n+1)*6) := Nat.mul_le_mul_left _ v
    _ ≤ 2^(84*k) := by rw [←pow_add];exact Nat.pow_le_pow_right (by decide) (by unfold k;omega)
    _ ≤ 3^(53*k) := by rw [pow_mul,pow_mul];exact Nat.pow_le_pow_left (by decide : 2^84≤3^53) k
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold k;omega)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTernaryMod.primitive, #[`CrossScale.unique_back]),
      (`ForestTernaryMod.separate, #[`Nat.mod_add_div]),
      (`ForestTernaryMod.width, #[`Nat.pow_le_pow_left,`Nat.pow_le_pow_right])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTernaryMod
