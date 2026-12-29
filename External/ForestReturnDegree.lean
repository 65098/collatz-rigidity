import ForestReturnHamming

-- Retain both the odd-rank and the clock-index separation.

namespace ForestReturnDegree
open ForestGateFamily FloorVisits IslandPortRatioRelayDrop Clock24 Finset ForestOddMask ForestOddTight

open ForestOddGoodDegree

theorem degree {n t q z u p : ℕ} {W : Finset ℕ} (h : 2^128≤n) (T : t≤5*height n)
    (U : 47*height n/100≤u) (A : u≤t) (Q0 : ∀ y∈W,odds y u=p)
    (L : ∀ x∈W,Landing (2^(stop n)) x z t ∧ odds x t=q)
    (H : ∀ x∈W,x≤2^(IslandPortRatioRelayTop.top n))
    (D : ∀ x∈W,2^(gate n-41*height n/1000000)≤
      (W.filter fun y=>y%2^(height n/3)=x%2^(height n/3)).card)
    (x) (X : x∈W) :
    2^(gate n-42*height n/1000000)≤
      (W.filter fun y=>y%2^(height n/3)=x%2^(height n/3) ∧ Far n t q z x y ∧
        height n/1000<(ForestOddDistance.diff x y u p).card ∧
        x%2^(35*height n/100)≠y%2^(35*height n/100) ∧
        height n/1000 < (ForestReturnHamming.mism x y u).card).card := by
  let S := W.filter fun y=>y%2^(height n/3)=x%2^(height n/3)
  have size : 1000000≤height n := by have := (StripPoolRates.room h).1; omega
  have large := (ForestOddTight.scale h).1
  unfold IslandPortRatioFutureScale.E at large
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
  let R := S.filter (Far n t q z x)
  let G := fun y => height n/1000 < (ForestOddDistance.diff x y u p).card
  have early : (R.filter fun y => ¬G y).card ≤ 2^(45*height n/100) := by
    have sub : (R.filter fun y => ¬G y) ⊆ W :=
      (filter_subset ..).trans ((filter_subset ..).trans (filter_subset ..))
    exact ForestOddEarlyBall.ball (x:=x) h (A.trans T) U
      (fun i I => Q0 i (sub I)) (fun i I => H i (sub I))
      (fun i I => le_of_not_gt (mem_filter.mp I).2)
  let k := 35*height n/100
  let P := fun y => x%2^k≠y%2^k
  have same : ((R.filter G).filter fun y => ¬P y).card ≤ 2^(45*height n/100) := by
    let A := (R.filter G).filter fun y => ¬P y
    have sub : A ⊆ W :=
      (filter_subset ..).trans ((filter_subset ..).trans ((filter_subset ..).trans (filter_subset ..)))
    have eq (y) (Y : y∈A) : x%2^k=y%2^k := not_not.mp (mem_filter.mp Y).2
    rw [←card_range (2^(45*height n/100))]
    apply card_le_card_of_injOn (fun y => y/2^k)
    · intro y Y
      apply mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr
      rw [←pow_add]
      apply (H y (sub Y)).trans_lt
      apply Nat.pow_lt_pow_right (by decide)
      unfold k IslandPortRatioRelayTop.top
      omega
    intro y Y w V e
    change y/2^k=w/2^k at e
    have a := Nat.mod_add_div y (2^k)
    rw [(eq y Y).symm.trans (eq w V),e,Nat.mod_add_div] at a
    exact a.symm
  let Y := (R.filter G).filter P
  let J := fun y => height n/1000 < (ForestReturnHamming.mism x y u).card
  have small : (Y.filter fun y => ¬J y).card ≤ 2^(45*height n/100) := by
    have sub : (Y.filter fun y => ¬J y) ⊆ W :=
      (filter_subset ..).trans ((filter_subset ..).trans ((filter_subset ..).trans
        ((filter_subset ..).trans (filter_subset ..))))
    exact ForestReturnHamming.ball (x:=x) h (A.trans T) U
      (fun i I => H i (sub I))
      (fun i I => le_of_not_gt (mem_filter.mp I).2)
  let m := gate n-42*height n/1000000
  have cost : 2^m + 2^(height n/16)*2^(height n/16) + 2^(45*height n/100) + 2^(45*height n/100) + 2^(45*height n/100) ≤
      2^(gate n-41*height n/1000000) := by
    rw [←pow_add]
    have h1 : 2^(height n/16+height n/16)≤2^m :=
      Nat.pow_le_pow_right (by decide) (by unfold m gate IslandPortRatioRelayTop.top;omega)
    have h2 : 2^(45*height n/100)≤2^m :=
      Nat.pow_le_pow_right (by decide) (by unfold m gate IslandPortRatioRelayTop.top;omega)
    apply le_trans (b:=2^(m+3))
    · rw [pow_add 2 m 3,show (2:ℕ)^3=8 by decide];omega
    exact Nat.pow_le_pow_right (by decide) (by unfold m gate IslandPortRatioRelayTop.top;omega)
  have c : _ ≤ S.card := cost.trans (D x X)
  have q1 : R.card + (S.filter fun i => ¬Far n t q z x i).card = S.card :=
    card_filter_add_card_filter_not ..
  have q2 := card_filter_add_card_filter_not (s:=R) G
  have q3 := card_filter_add_card_filter_not (s:=R.filter G) P
  have q4 := card_filter_add_card_filter_not (s:=Y) J
  have v : 2^m ≤ (Y.filter J).card := by unfold Y at q4 small ⊢;omega
  simpa only [Y,J,m,R,G,S,P,k,filter_filter,and_assoc] using v

open Lean in
run_cmd do
  let n := `ForestReturnDegree.degree
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestReturnHamming.ball,`ForestOddEarlyBall.ball,`ForestOddMask.encode,`ForestOddBall.bound,`ForestOddMaskInj.inj,
      `Finset.card_le_card_of_injOn,`Nat.mod_add_div] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestReturnDegree
