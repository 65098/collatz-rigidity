import ForestSplitResult

namespace ForestReturnHamming
open ForestGateFamily Clock24 CrossScale Finset ForestOddDistance ForestOddBall ForestOddRank

def mism (x y u : ℕ) := (range u).filter fun j=>run x j%2≠run y j%2

theorem ball {n u x : ℕ} {S : Finset ℕ} (h : 2^128≤n) (T : u≤5*height n)
    (U : 47*height n/100≤u)
    (H : ∀ y∈S,y≤2^(IslandPortRatioRelayTop.top n))
    (D : ∀ y∈S,(mism x y u).card≤height n/1000) :
    S.card ≤ 2^(45*height n/100) := by
  have size : 1000≤height n := by have := (StripPoolRates.room h).1;omega
  let k := IslandPortRatioRelayTop.top n-u+1
  let A := small u (height n/1000) ×ˢ range (2^k)
  have C : S.card≤A.card := by
    apply card_le_card_of_injOn (fun y => (mism x y u,y/2^u))
    · intro y Y
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (filter_subset ..),D y Y⟩,
        mem_range.mpr ?_⟩
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos u)).mpr
      rw [←pow_add]
      exact (H y Y).trans_lt (Nat.pow_lt_pow_right (by decide) (by unfold k;omega))
    intro y Y w W e
    obtain ⟨a,c⟩ := Prod.mk.inj e
    have r : y%2^u=w%2^u := by
      apply ForestMixedPrefix.converse
      intro j l
      have v : j∈mism x y u ↔ j∈mism x w u := by rw [a]
      simp only [mism,mem_filter,mem_range,l,true_and] at v
      omega
    have E := Nat.mod_add_div y (2^u)
    rw [r,c,Nat.mod_add_div] at E
    exact E.symm
  apply C.trans
  unfold A
  rw [card_product,card_range]
  apply (Nat.mul_le_mul_right _ (ForestOddBall.bound T size)).trans
  rw [←pow_add]
  unfold k IslandPortRatioRelayTop.top
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem ranks {x y u p : ℕ} (X:odds x u=p) (Y:odds y u=p) :
    (mism x y u).card≤2*(ForestOddDistance.diff x y u p).card := by
  have rise (z i j : ℕ) (a : i<j) (h : run z i%2=1) : odds z i<odds z j := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show i+1≤j from a)
    rw [ChargeLanding.splitOdds,odds,h]
    omega
  have side {a b j : ℕ} (A : odds a u=p) (B : odds b u=p)
      (l : j<u) (r : run b j%2=1) (e : run a j%2≠1) : j∈times a b u p := by
    have c := rise b j u l r
    refine mem_filter.mpr ⟨mem_range.mpr l,r,mem_filter.mpr ⟨mem_range.mpr (c.trans_eq B),?_⟩⟩
    intro eq
    obtain ⟨i,_,m,w,g⟩ := value c
    obtain ⟨k,_,_,v,f⟩ := value (c.trans_eq (B.trans A.symm))
    have h := Nat.pow_right_injective (by decide : 1<2) (g.symm.trans (eq.symm.trans f))
    have t : i=j := by
      rcases lt_trichotomy i j with a|a|a
      · exact ((rise b _ _ a w).ne m).elim
      · exact a
      · exact ((rise b _ _ a r).ne m.symm).elim
    rw [←t,h] at e
    exact e v
  have sub : mism x y u ⊆ times x y u p ∪ times y x u p := by
    intro j J
    obtain ⟨l,e⟩ := mem_filter.mp J
    have a := mem_range.mp l
    by_cases c : run y j%2=1
    · exact mem_union_left _ (side X Y a c (by omega))
    exact mem_union_right _ (side Y X a (by omega) c)
  have sym : ForestOddDistance.diff y x u p=ForestOddDistance.diff x y u p := by
    ext i
    simp only [ForestOddDistance.diff,mem_filter,ne_comm]
  apply (card_le_card sub).trans
  apply (card_union_le ..).trans
  rw [two_mul]
  exact Nat.add_le_add (ForestOddDistance.bound ..) ((ForestOddDistance.bound ..).trans_eq (congrArg card sym))

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestReturnHamming.ball, #[`ForestOddBall.bound,`ForestMixedPrefix.converse]),
      (`ForestReturnHamming.ranks, #[`ForestOddDistance.bound,`ForestOddRank.value])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestReturnHamming
