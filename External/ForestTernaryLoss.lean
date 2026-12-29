import ForestTernaryMod
namespace ForestTernaryLoss
open CrossScale Clock24

theorem digits {x y t q k : ℕ} (e : run x t=run y t) (p : odds x t=q) (r : odds y t=q)
    (d : x%3^k≠y%3^k) :
    OddCharge.loss x t%3^q=OddCharge.loss y t%3^q ∧
    OddCharge.loss x t%3^(q+k)≠OddCharge.loss y t%3^(q+k) := by
  have eq : OddCharge.loss x t+3^q*x=OddCharge.loss y t+3^q*y := by
    have X := Nat.sub_add_cancel (OddCharge.ordered x t)
    have Y := Nat.sub_add_cancel (OddCharge.ordered y t)
    change OddCharge.loss x t+OddCharge.base x t=OddCharge.top x t at X
    change OddCharge.loss y t+OddCharge.base y t=OddCharge.top y t at Y
    unfold OddCharge.base OddCharge.top at X Y
    rw [p,e] at X
    rw [r] at Y
    exact X.trans Y.symm
  have same (m : ℕ) : Nat.ModEq m (OddCharge.loss x t+3^q*x) (OddCharge.loss y t+3^q*y) :=
    congrArg (fun z => z%m) eq
  constructor
  · have base : Nat.ModEq (3^q) (3^q*x) (3^q*y) :=
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).symm
    exact base.add_right_cancel (same _)
  intro h
  have v := Nat.ModEq.add_left_cancel (show Nat.ModEq (3^(q+k))
    (OddCharge.loss x t) (OddCharge.loss y t) from h) (same _)
  change 3^q*x % 3^(q+k) = 3^q*y % 3^(q+k) at v
  rw [pow_add,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left] at v
  exact d (Nat.eq_of_mul_eq_mul_left (by positivity) v)

open Lean in
run_cmd do
  let n := `ForestTernaryLoss.digits
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Classical.choice,`Quot.sound].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`OddCharge.ordered,`Nat.ModEq.add_left_cancel,`Nat.mul_mod_mul_left] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestTernaryLoss
