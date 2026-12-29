import ForestMixedResult

namespace ForestMixedDelay
open ForestGateFamily Clock24 CrossScale

theorem near {n a c x y t : ℕ} (le : a≤c) (w : y≤2^c) (T : t≤5*height n)
    (e : run x t=run y t) (q : odds x t=odds y t) (h : ∀ u≤t,2^a<run x u) :
    y<x+2^(c+2-a)*(5*height n+1) := by
  have L := GuardPeakClock.loss (a:=2^a) (y:=x) t (fun i I => (h i I.le).le)
  have R := OddCharge.ordered y t
  unfold OddCharge.base OddCharge.top at R
  rw [←e,←q] at R
  have g : (3*2^a)*y ≤ (3*2^a)*x+odds x t*y := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.two_pow_pos t)
      ((Nat.two_pow_pos a).trans (h t le_rfl)))
    linarith only [Nat.mul_le_mul_right y L,Nat.mul_le_mul_left (3*2^a*x) R]
  have u : 2^c≤3*2^a*2^(c+2-a) := by
    rw [mul_assoc,←pow_add,show a+(c+2-a)=c+2 by omega]
    exact (Nat.pow_le_pow_right (by decide : 0<2) (show c≤c+2 by omega)).trans
      (Nat.le_mul_of_pos_left _ (by decide))
  have v : odds x t*y<3*2^a*(2^(c+2-a)*(5*height n+1)) := by
    rw [←mul_assoc,mul_comm (odds x t)]
    exact (Nat.mul_le_mul_right _ (w.trans u)).trans_lt
      (Nat.mul_lt_mul_of_pos_left ((ForestGateFiber.oddCount ..).trans_lt (Nat.lt_succ_of_le T))
        ((Nat.two_pow_pos _).trans_le u))
  apply Nat.lt_of_mul_lt_mul_left (a:=3*2^a)
  rw [mul_add]
  exact g.trans_lt (Nat.add_lt_add_left v _)

theorem delay {n a c x y t r k : ℕ} (le : a≤c) (v : x≤2^c) (w : y≤2^c)
    (T : t≤5*height n) (ne : x≠y) (p : x%2^r=y%2^r) (m : x%3^k=y%3^k)
    (big : 2^(c+2-a)*(5*height n+1)≤2^r*3^k)
    (e : run x t=run y t) (q : odds x t=odds y t) :
    ∃ u≤t,run x u≤2^a ∨ run y u≤2^a := by
  by_contra! h
  exact ForestTernaryMod.separate ne
    (near le v T e.symm q.symm (fun i I => (h i I).2))
    (near le w T e q (fun i I => (h i I).1)) big
    ((Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow r k (by decide : Nat.Coprime 2 3))).mp ⟨p,m⟩)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestMixedDelay.near, #[`GuardPeakClock.loss,`OddCharge.ordered,`ForestGateFiber.oddCount]),
      (`ForestMixedDelay.delay, #[`ForestMixedDelay.near,`ForestTernaryMod.separate,`Nat.modEq_and_modEq_iff_modEq_mul])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestMixedDelay
