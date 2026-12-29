import ForestOddLinear

namespace ForestOddCutInj
open ForestGateFamily FloorVisits Clock24 CrossScale

theorem inj {n a u p : ℕ} {V : Finset ℕ} (T : u≤5*height n)
    (l : a≤IslandPortRatioRelayTop.top n)
    (big : 2^(IslandPortRatioRelayTop.top n+2-a)*(5*height n+1)≤2^(height n/3))
    (P : ∀ x∈V,∀ y∈V,x%2^(height n/3)=y%2^(height n/3))
    (H : ∀ x∈V,x≤2^(IslandPortRatioRelayTop.top n))
    (L : ∀ x∈V,Landing (2^a) x (run x u) u ∧ odds x u=p) :
    Set.InjOn (fun x => run x u) V := by
  intro x X y Y e
  cases u with
  | zero => exact e
  | succ t =>
    change run x (t+1)=run y (t+1) at e
    obtain ⟨A,q⟩ := L x X
    obtain ⟨B,r⟩ := L y Y
    rw [←e] at B
    have lo : 2^(a-1)≤run x (t+1) := by
      have w := A.2.2 t (Nat.lt_succ_self t)
      rw [run]
      unfold CrossScale.T
      cases a with
      | zero => norm_num at w ⊢; split <;> omega
      | succ a => rw [pow_succ] at w; simp only [Nat.succ_sub_one]; split <;> omega
    by_contra ne
    exact ForestTernaryMod.separate ne
      (ForestTernaryStep.close l lo B A (r.trans q.symm) T (H x X))
      (ForestTernaryStep.close l lo A B (q.trans r.symm) T (H y Y)) big (P x X y Y)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestOddCutInj.inj, #[`ForestTernaryMod.separate,`ForestTernaryStep.close])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestOddCutInj
