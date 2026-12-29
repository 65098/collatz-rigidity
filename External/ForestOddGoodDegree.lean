import ForestOddRigid

namespace ForestOddGoodDegree
open ForestGateFamily FloorVisits IslandPortRatioRelayDrop Clock24 Finset ForestOddMask ForestOddTight

def Far (n t q z x y : ℕ) := height n/1000 < (changed (height n/2) (2^t*z) t q x y).card

noncomputable instance (n t q z x y : ℕ) : Decidable (Far n t q z x y) := by unfold Far; infer_instance

theorem degree {n t q z : ℕ} {W : Finset ℕ} (h : 2^128≤n) (T : t≤5*height n)
    (L : ∀ x∈W,Landing (2^(stop n)) x z t ∧ odds x t=q)
    (H : ∀ x∈W,x≤2^(IslandPortRatioRelayTop.top n))
    (D : ∀ x∈W,2^(gate n-41*height n/1000000)≤
      (W.filter fun y=>y%2^(height n/3)=x%2^(height n/3)).card)
    (x) (X : x∈W) :
    2^(gate n-42*height n/1000000)≤
      (W.filter fun y=>y%2^(height n/3)=x%2^(height n/3) ∧ Far n t q z x y).card := by
  let S := W.filter fun y=>y%2^(height n/3)=x%2^(height n/3)
  have size : 1000000≤height n := by have := (StripPoolRates.room h).1; omega
  have Q : q≤5*height n := (L x X).2 ▸ (ForestGateFiber.oddCount x t).trans T
  have fee : (S.filter fun i => ¬Far n t q z x i).card ≤ 2^(height n/16)*2^(height n/16) := by
    have sub : (S.filter fun i => ¬Far n t q z x i) ⊆ S := filter_subset ..
    have w : S ⊆ W := filter_subset ..
    apply le_trans _ (Nat.mul_le_mul (ForestOddBall.bound Q (by omega)) (ForestOddBall.bound T (by omega)))
    apply ForestOddMask.encode (x:=x) (a:=height n/2) (Z:=2^t*z)
      (fun i I => (L i (w (sub I))).2) _ _ (fun i I => le_of_not_gt (mem_filter.mp I).2)
    intro i I j J
    have U := w (sub I)
    have V := w (sub J)
    exact ForestOddMaskInj.inj h T (L i U).1 (L j V).1 (L i U).2 (L j V).2
      ((mem_filter.mp (sub I)).2.trans (mem_filter.mp (sub J)).2.symm) (H i U) (H j V)
  have cost : 2^(gate n-42*height n/1000000)+2^(height n/16)*2^(height n/16) ≤
      2^(gate n-41*height n/1000000) := by
    rw [←pow_add]
    unfold gate IslandPortRatioRelayTop.top
    apply le_trans (Nat.add_le_add_left (Nat.pow_le_pow_right (n:=2) (by decide)
      (show height n/16+height n/16 ≤ gate n-42*height n/1000000 by
        unfold gate IslandPortRatioRelayTop.top;omega)) _)
    unfold gate IslandPortRatioRelayTop.top
    rw [←mul_two,←pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have c : _ ≤ S.card := cost.trans (D x X)
  rw [←card_filter_add_card_filter_not (Far n t q z x)] at c
  have v : 2^(gate n-42*height n/1000000) ≤ (S.filter (Far n t q z x)).card := by omega
  simpa only [S,filter_filter] using v

open Lean in
run_cmd do
  let n := `ForestOddGoodDegree.degree
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestOddMask.encode,`ForestOddBall.bound,`ForestOddMaskInj.inj] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestOddGoodDegree
