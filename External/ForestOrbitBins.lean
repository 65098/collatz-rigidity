import StripPoolShield

namespace ForestOrbitBins
open GuardLinkTopWindow GuardDualFuture Finset

theorem bins (n B : ℕ) (h : 0<B) (S : Finset ℕ)
    (box : ∀ x∈S,B≤x ∧ x<2*B)
    (sep : ∀ x∈S,∀ y∈S,x≠y → ¬Close (GuardLinkTopWindow.K n) x y) :
    S.card≤GuardLinkTopWindow.K n := by
  let k := GuardLinkTopWindow.K n
  have pos : 0<k := Nat.two_pow_pos _
  have lo (x) (u : x∈S) : k≤k*x/B :=
    (Nat.le_div_iff_mul_le h).mpr (Nat.mul_le_mul_left _ (box x u).1)
  change S.card ≤ k
  rw [←card_range k]
  apply card_le_card_of_injOn (fun x => k*x/B-k)
  · intro x u
    have b : k*x/B<k*2 := (Nat.div_lt_iff_lt_mul h).mpr (by
      rw [mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left (box x u).2 pos)
    exact mem_range.mpr (show k*x/B-k<k by omega)
  intro x u y v e
  by_contra ne
  apply sep x u y v ne
  change k*x/B-k=k*y/B-k at e
  have q : k*x/B=k*y/B := by have := lo x u; have := lo y v; omega
  have z := Nat.mod_add_div (k*x) B
  rw [q] at z
  have := Nat.mod_add_div (k*y) B
  have := Nat.mod_lt (k*x) h
  have := Nat.mod_lt (k*y) h
  have := (box x u).1
  have := (box y v).1
  change k*x≤(k+1)*y ∧ k*y≤(k+1)*x
  rw [Nat.succ_mul,Nat.succ_mul]
  omega

theorem normalize (B x : ℕ) (p : 0<x) (h : x≤B) :
    ∃ l : ℕ,B≤2^l*x ∧ 2^l*x<2*B := by
  have w : ∃ l : ℕ,B≤2^l*x :=
    ⟨B,Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ p)⟩
  refine ⟨Nat.find w,Nat.find_spec w,?_⟩
  cases e : Nat.find w with
  | zero => simp only [pow_zero,one_mul]; omega
  | succ l =>
    have q : 2^l*x<B := Nat.lt_of_not_ge (Nat.find_min w (show l<Nat.find w by omega))
    rw [pow_succ',mul_assoc]
    omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestOrbitBins.bins, #[`Finset.card_le_card_of_injOn,`Nat.mod_add_div]),
      (`ForestOrbitBins.normalize, #[`Nat.find_min,`Nat.find_spec])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestOrbitBins
