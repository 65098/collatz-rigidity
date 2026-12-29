import ForestDeltaResult

namespace ForestRectInj
open ForestDeltaError CrossScale

theorem inj {a t k x p : ℕ} {W:Finset ℕ} (T:a≤t) (H:∀ q∈W,q<2^a) :
    Set.InjOn (fun q => err (x+3^k*q) t p) W := by
  intro i I j J E
  change err (x+3^k*i) t p=err (x+3^k*j) t p at E
  unfold err at E
  have h : 2^t*run (x+3^k*i) t+3^p*(x+3^k*j)=2^t*run (x+3^k*j) t+3^p*(x+3^k*i) := by
    exact_mod_cast (sub_eq_sub_iff_add_eq_add.mp E)
  have f : Nat.ModEq (2^t) (3^p*(x+3^k*j)) (3^p*(x+3^k*i)) := by
    rw [add_comm,add_comm (2^t*run (x+3^k*j) t)] at h
    exact (Nat.add_mul_mod_self_left _ _ _).symm.trans
      ((congrArg (fun w => w%2^t) h).trans (Nat.add_mul_mod_self_left _ _ _))
  have g := Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow t p (by decide : Nat.Coprime 2 3)) f
  have q : j%2^t=i%2^t := Nat.ModEq.cancel_left_of_coprime
    (Nat.Coprime.pow t k (by decide : Nat.Coprime 2 3)) (Nat.ModEq.add_left_cancel' x g)
  have l := Nat.pow_le_pow_right (by decide : 0<2) T
  rw [Nat.mod_eq_of_lt ((H j J).trans_le l),Nat.mod_eq_of_lt ((H i I).trans_le l)] at q
  exact q.symm

theorem offset {x y q k t p : ℕ} (E:run (x+3^k*q) t=run (y+3^k*q) t) :
    err (y+3^k*q) t p=err (x+3^k*q) t p+3^p*((x:ℤ)-y) := by
  unfold err
  rw [E]
  push_cast
  ring

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestRectInj.inj, #[`Nat.ModEq.cancel_left_of_coprime,`Nat.Coprime.pow]),
      (`ForestRectInj.offset, #[`ForestDeltaError.err])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestRectInj
