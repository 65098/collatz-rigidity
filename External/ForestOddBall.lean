import ForestOddFamily

namespace ForestOddBall
open Finset

def small (t d : ℕ) := (range t).powerset.filter (fun s => s.card≤d)

theorem weighted (t d : ℕ) : (small t d).card*256^t ≤ 256^d*257^t := by
  have e : (257:ℕ)^t = ∑ s∈(range t).powerset,256^((range t \ s).card) := by
    simpa only [prod_const,card_range,one_pow,one_mul] using
      (prod_add (fun _ => (1:ℕ)) (fun _ => 256) (range t))
  rw [e,mul_sum,←smul_eq_mul,←sum_const]
  have sub : small t d ⊆ (range t).powerset := filter_subset ..
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _))
  refine sum_le_sum fun s S => ?_
  obtain ⟨u,h⟩ := mem_filter.mp S
  rw [card_sdiff_of_subset (mem_powerset.mp u),card_range,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem bound {B t : ℕ} (T : t≤5*B) (h : 1000≤B) :
    (small t (B/1000)).card ≤ 2^(B/16) := by
  have p : (257:ℕ)^128 ≤ 2*256^128 := by decide
  have v : (257:ℕ)^t ≤ 2^(t/128+1)*256^t := by
    apply (Nat.pow_le_pow_iff_left (by decide : 128≠0)).mp
    rw [←pow_mul,mul_comm t,pow_mul,mul_pow,←pow_mul 256,mul_comm t,pow_mul 256]
    apply (Nat.pow_le_pow_left p t).trans
    rw [mul_pow,←pow_mul 2]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) (by omega))
  apply Nat.le_of_mul_le_mul_right _ (show 0<256^t by positivity)
  apply (weighted t (B/1000)).trans
  apply (Nat.mul_le_mul_left _ v).trans
  rw [←mul_assoc,show (256:ℕ)=2^8 by decide,←pow_mul,←pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestOddBall.weighted, #[`Finset.prod_add,`Finset.card_sdiff_of_subset]),
      (`ForestOddBall.bound, #[`ForestOddBall.weighted,`Nat.pow_le_pow_left])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestOddBall
