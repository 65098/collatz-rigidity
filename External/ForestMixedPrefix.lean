import ForestRadixResult
namespace ForestMixedPrefix
open Clock24 CrossScale

theorem «prefix» {x y r : ℕ} (e : x%2^r=y%2^r) :
    ∀ t≤r,odds x t=odds y t ∧ (t<r → run x t%2=run y t%2) := by
  have eq (t : ℕ) (h : t≤r) : odds x t=odds y t := by
    have aux (z : ℕ) : odds z t=odds (z%2^r) t := by
      have w := (DeepFork.shadow (z%2^r) (2^(r-t)*(z/2^r)) t).1
      rwa [←mul_assoc,←pow_add,Nat.add_sub_of_le h,Nat.mod_add_div] at w
    rw [aux x,aux y,e]
  intro t u
  refine ⟨eq t u,fun h => ?_⟩
  have g := eq (t+1) h
  rw [odds,odds,eq t u] at g
  exact Nat.add_left_cancel g

theorem converse {x y r : ℕ} (h : ∀ t<r,run x t%2=run y t%2) : x%2^r=y%2^r := by
  have eq : odds x r=odds y r ∧ OddCharge.loss x r=OddCharge.loss y r := by
    induction r with
    | zero => simp [odds,OddCharge.loss,OddCharge.top,OddCharge.base,run]
    | succ r ih =>
      obtain ⟨e,g⟩ := ih (fun t ht => h t (by omega))
      rw [odds,odds,OddCharge.exactLoss,OddCharge.exactLoss,e,g,h r (by omega)]
      exact ⟨rfl,rfl⟩
  have m (z : ℕ) : Nat.ModEq (2^r) (OddCharge.loss z r+3^odds z r*z) 0 := by
    apply Nat.modEq_zero_iff_dvd.mpr
    change 2^r ∣ OddCharge.loss z r+OddCharge.base z r
    rw [OddCharge.loss,Nat.sub_add_cancel (OddCharge.ordered z r)]
    exact dvd_mul_right _ _
  have u := (m x).trans (m y).symm
  rw [eq.1,eq.2] at u
  exact Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow r (odds y r) (by decide : Nat.Coprime 2 3))
    (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) u)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestMixedPrefix.prefix, #[`DeepFork.shadow]),
      (`ForestMixedPrefix.converse, #[`OddCharge.exactLoss,`OddCharge.ordered,`Nat.ModEq.cancel_left_of_coprime])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestMixedPrefix
