import ForestOddMaskInj
import ForestOddGreedy

namespace ForestOddMaskSelect
open ForestGateFamily FloorVisits IslandPortRatioRelayDrop Clock24 Finset ForestOddMask

theorem select {n t q z : ℕ} {S : Finset ℕ} (h : 2^128≤n)
    (B : 2^(height n/3)<S.card) (T : t≤5*height n)
    (L : ∀ x∈S,Landing (2^(stop n)) x z t ∧ odds x t=q)
    (P : ∀ x∈S,∀ y∈S,x%2^(height n/3)=y%2^(height n/3))
    (H : ∀ x∈S,x≤2^(IslandPortRatioRelayTop.top n)) :
    ∃ V⊆S,2^(height n/5)<V.card ∧ ∀ x∈V,∀ y∈V,x≠y →
      height n/1000 < (changed (height n/2) (2^t*z) t q x y).card := by
  classical
  let R := fun x y => (changed (height n/2) (2^t*z) t q x y).card≤height n/1000
  have sym : ∀ x y,R x y → R y x := by
    intro x y
    unfold R changed
    simp only [ne_comm (a:=code _ _ _ _ y _)]
    exact id
  have refl : ∀ x,R x x := by simp [R,changed]
  have size : 1000≤height n := by have := (StripPoolRates.room h).1;omega
  have fee (x) (X : x∈S) :
      (S.filter (R x)).card≤2^(height n/16)*2^(height n/16) := by
    have Q : q≤5*height n := (L x X).2 ▸ (ForestGateFiber.oddCount x t).trans T
    have sub : S.filter (R x) ⊆ S := filter_subset ..
    apply le_trans _ (Nat.mul_le_mul (ForestOddBall.bound Q size) (ForestOddBall.bound T size))
    apply ForestOddMask.encode (x:=x) (a:=height n/2) (Z:=2^t*z)
      (fun i I => (L i (sub I)).2) _ _ (fun i I => (mem_filter.mp I).2)
    intro i I j J
    exact ForestOddMaskInj.inj h T (L i (sub I)).1 (L j (sub J)).1 (L i (sub I)).2
      (L j (sub J)).2 (P i (sub I) j (sub J)) (H i (sub I)) (H j (sub J))
  obtain ⟨V,u,c,d⟩ := ForestOddGreedy.select sym refl _ fee
  refine ⟨V,u,?_,fun x X y Y ne => lt_of_not_ge (d x X y Y ne)⟩
  apply Nat.lt_of_mul_lt_mul_right
  apply lt_of_le_of_lt _ (B.trans_le c)
  rw [←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

open Lean in
run_cmd do
  let n := `ForestOddMaskSelect.select
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestOddMask.encode,`ForestOddBall.bound,`ForestOddGreedy.select,`ForestOddMaskInj.inj] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestOddMaskSelect
