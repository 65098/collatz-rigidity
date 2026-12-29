import ForestTriTreeJoint

namespace ForestTriRich
open ForestGateFamily ForestOddTight Finset ForestTriTreeSum ForestTriTreePrice ForestTriTreeWeight

-- Refine ForestTriTreePrice.price and ForestTriTreeTail.tail by one ppm.
theorem price185 {n : ℕ} (h:2^128≤n) :
    let j:=depth n
    let b:=400*height n/1000000
    6^j≤2^(gate n-185*height n/1000000)*(3^b*2^(j-b)) := by
  intro j b
  have size := (StripPoolRates.room h).1
  obtain ⟨_,u,v⟩ := bounds n
  have l : b≤j := by
    unfold j b
    unfold gate IslandPortRatioRelayTop.top at v
    omega
  have a : 2^(b/2)*2^b ≤ 3^b := by
    have w := Nat.pow_le_pow_left (show 2*2^2 ≤ (3:ℕ)^2 by decide) (b/2)
    rw [mul_pow,←pow_mul,←pow_mul] at w
    have z := Nat.mul_le_mul w (Nat.pow_le_pow_left (by decide : 2≤3) (b-2*(b/2)))
    rw [mul_assoc,←pow_add,←pow_add 3,show 2*(b/2)+(b-2*(b/2))=b by omega] at z
    exact z
  have g : 3^j ≤ 2^(gate n-185*height n/1000000)*2^(b/2) := by
    apply u.trans
    apply le_trans (Nat.mul_le_mul_right _ (show 3≤(2:ℕ)^2 by decide))
    rw [←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold b;omega)
  rw [show (6:ℕ)=3*2 by decide,mul_pow]
  apply (Nat.mul_le_mul_right _ g).trans
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  have w := Nat.mul_le_mul_right (2^(j-b)) a
  rwa [mul_assoc,←pow_add,Nat.add_sub_of_le l] at w

theorem tail185 {n : ℕ} {W:Finset ℕ} (h:2^128≤n) (H:∀ q∈W,q<2^gate n) :
    (W.filter fun q=>400*height n/1000000≤loss W (depth n) q).card≤
      2^(gate n-185*height n/1000000) := by
  let j := depth n
  let b := 400*height n/1000000
  let A := W.filter fun q=>b≤loss W j q
  have sub : A ⊆ W.image (fun q=>q%3^j) := by
    intro q Q
    have I := (mem_filter.mp Q).1
    refine mem_image.mpr ⟨q,I,Nat.mod_eq_of_lt ((H q I).trans_le ?_)⟩
    exact (bounds n).1.le
  have fee (q) (Q:q∈A) : 3^b*2^(j-b)≤weight W j q := by
    have m : b≤loss W j q := (mem_filter.mp Q).2
    have l : loss W j q ≤ j := by
      unfold loss
      exact (card_filter_le ..).trans (card_range j).le
    unfold weight
    calc
      _ = 3^b*2^(loss W j q-b)*2^(j-loss W j q) := by
        rw [mul_assoc,←pow_add,show loss W j q-b+(j-loss W j q)=j-b by omega]
      _ ≤ 3^b*3^(loss W j q-b)*2^(j-loss W j q) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
      _ = _ := by rw [←pow_add,Nat.add_sub_of_le m]
  apply Nat.le_of_mul_le_mul_right _ (show 0<3^b*2^(j-b) by positivity)
  apply le_trans _ (price185 h)
  apply le_trans _ (ForestTriTreeSum.sum W j)
  apply le_trans _ (sum_le_sum_of_subset sub)
  change A.card * _ ≤ _
  rw [←smul_eq_mul,←sum_const]
  exact sum_le_sum fee

theorem rich {n:ℕ} {S:Finset ℕ} {f:ℕ→ℕ} (h:2^128≤n)
    (B:2^(gate n-184*height n/1000000)<S.card) (I:Set.InjOn f S)
    (H:∀ q∈S,f q<2^gate n) :
    ∃ U⊆S,2^(gate n-185*height n/1000000)<U.card ∧
      ∀ q∈U,19*height n/100≤((range (height n/5)).filter fun j=>full (S.image f) j (f q)).card := by
  let W := S.image f
  let P := fun q => 400*height n/1000000≤loss W (depth n) (f q)
  have size := (StripPoolRates.room h).1
  have small : (S.filter P).card ≤ 2^(gate n-185*height n/1000000) := by
    apply le_trans _ (tail185 (W:=W) h (by
      intro v V
      obtain ⟨q,Q,rfl⟩ := mem_image.mp V
      exact H q Q))
    apply card_le_card_of_injOn f _ (I.mono (filter_subset ..))
    intro q Q
    obtain ⟨Y,e⟩ := mem_filter.mp Q
    exact mem_filter.mpr ⟨mem_image_of_mem _ Y,e⟩
  refine ⟨S.filter fun q=>¬P q,filter_subset ..,?_,?_⟩
  · have big : 2^(gate n-185*height n/1000000)*2<S.card := by
      rw [←pow_succ]
      apply lt_of_le_of_lt _ B
      exact Nat.pow_le_pow_right (by decide) (by unfold gate IslandPortRatioRelayTop.top;omega)
    have a := card_filter_add_card_filter_not P (s:=S)
    omega
  intro q Q
  have v := (mem_filter.mp Q).2
  unfold P at v
  have m : height n/5≤depth n := by
    have a := (bounds n).2.2
    unfold gate IslandPortRatioRelayTop.top at a
    omega
  let R := fun j => full W j (f q)
  have l : ((range (height n/5)).filter fun j=>¬R j).card≤loss W (depth n) (f q) :=
    card_le_card (filter_subset_filter _ (range_mono m))
  have c := card_filter_add_card_filter_not R (s:=range (height n/5))
  rw [card_range] at c
  change _ ≤ ((range (height n/5)).filter R).card
  omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTriRich.price185, #[`ForestTriTreePrice.bounds,`StripPoolRates.room]),
      (`ForestTriRich.tail185, #[`ForestTriRich.price185,`ForestTriTreeSum.sum]),
      (`ForestTriRich.rich, #[`ForestTriRich.tail185,`Finset.card_le_card_of_injOn])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTriRich
