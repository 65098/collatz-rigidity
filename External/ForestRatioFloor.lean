import ForestRatioChain
namespace ForestRatioFloor
open ForestRatioChain

def bill (R H P : ℕ) : List ℕ → ℕ
  | [] => H/(R*P)+1
  | v::L => branches R P v * bill R H v L

theorem step {R P v : ℕ} (p : 0<R) (q : 0<P) (b : 0<v) :
    v ≤ branches R P v * (R*P) := by
  have h : 2*v-2 < branches R P v * (R*P) :=
    (Nat.div_lt_iff_lt_mul (Nat.mul_pos p q)).mp (Nat.lt_succ_self _)
  omega

theorem floor (R P H : ℕ) (a : 0<R) (b : 0<P) (L : List ℕ) (g : ∀ v∈L,0<v) :
    H < bill R H P L * (R^(L.length+1)*P) := by
  induction L generalizing P with
  | nil =>
    simp only [bill,List.length_nil,zero_add,pow_one]
    exact (Nat.div_lt_iff_lt_mul (Nat.mul_pos a b)).mp (Nat.lt_succ_self _)
  | cons v L ih =>
    have p := g v (by simp)
    refine (ih v p (fun i hi => g i (by simp [hi]))).trans_le ?_
    calc
      _ ≤ bill R H v L * (R^(L.length+1)*(branches R P v*(R*P))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (step a b p))
      _ = _ := by rw [bill,List.length_cons,pow_succ R (L.length+1)];ring

open Lean in
run_cmd do
  for (n,dep) in #[(`ForestRatioFloor.step,`Nat.div_lt_iff_lt_mul),
      (`ForestRatioFloor.floor,`ForestRatioFloor.step)] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext,`Classical.choice,`Quot.sound].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestRatioFloor
