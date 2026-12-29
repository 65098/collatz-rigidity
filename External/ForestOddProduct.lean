import ForestOddTight
import ForestOddCut
import ForestOddCutInj

namespace ForestOddProduct
open ForestGateFamily GuardDualTable IslandPortRatioRelayMatch IslandPortRatioRelayDrop
open Finset FloorVisits Clock24 CrossScale Classical ForestOddTight

theorem product {n : ℕ} {D : ℕ → Data n} {U : Finset ℕ} (h : 2^128≤n)
    (rows : ForestOddResult.RankedRows D U) (hi : ∀ i∈U,∀ j d,mark (IslandPortRatioRelayTop.top n) (D i) j d≤2^(IslandPortRatioRelayTop.top n))
    (I : U.Nonempty) (j : Fin (n+1)) (d : Bool) :
    ∃ V : Finset ℕ,2^(height n/3+gate n-40*height n/1000000)<V.card ∧
      ∃ t≤5*height n,∃ q z,∃ u≤t,∃ p,
        (∀ x∈V,x≤2^(IslandPortRatioRelayTop.top n) ∧ Landing (2^(stop n)) x z t ∧
          odds x t=q ∧ Landing (2^(gate n)) x (run x u) u ∧ odds x u=p ∧
          Landing (2^(stop n)) (run x u) z (t-u) ∧ odds (run x u) (t-u)=q-p) ∧
        Set.InjOn (fun x => (x%2^(height n/3),run x u)) V := by
  obtain ⟨i,H⟩ := I
  let c := IslandPortRatioRelayTop.top n
  obtain ⟨b,_,w⟩ := scale h
  have eq : c=7922*height n/10000 := rfl
  have size := (StripPoolRates.room h).1
  obtain ⟨A,sub,p,L,_⟩ := rows i H (stop n) c le_rfl (by omega) le_rfl
  obtain ⟨t,T,q,f,g⟩ := L j d
  let X := fun x => mark c (D x) j d
  have inj : Set.InjOn X A := by
    intro x a y b e
    exact g a b (congrArg (fun z => z%3^ForestTernarySync.exponent n (stop n) c) e)
  have big : 2^(height n/3+(gate n-37*height n/1000000))<(A.image X).card := by
    rw [card_image_of_injOn inj]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by unfold gate IslandPortRatioRelayTop.top;omega)) p
  let z := mark (stop n) (D i) j d
  have group (x) (a : x∈A.image X) : Landing (2^(stop n)) x z t ∧ odds x t=q := by
    obtain ⟨k,K,rfl⟩ := mem_image.mp a
    exact f k K
  obtain ⟨l,le,pay⟩ := room h
  obtain ⟨V,v,bill,u,m,o,P⟩ := ForestOddCut.cut T group (gate n) l
  have upper (x) (a : x∈V) : x≤2^c := by
    obtain ⟨k,K,rfl⟩ := mem_image.mp (v a)
    exact hi k (mem_filter.mp (sub K)).1 j d
  refine ⟨V,?_,t,T,q,z,u,m,o,?_,?_⟩
  · have budget := Nat.mul_le_mul_left (2^(height n/3)) (price h)
    rw [←mul_assoc,←pow_add,←pow_add] at budget
    rw [show height n/3+gate n-40*height n/1000000 =
      height n/3+(gate n-40*height n/1000000) by unfold gate IslandPortRatioRelayTop.top;omega]
    exact Nat.lt_of_mul_lt_mul_right (budget.trans_lt (big.trans_le bill))
  · intro x a
    exact ⟨upper x a,(group x (v a)).1,(group x (v a)).2,P x a⟩
  intro x a y b e
  let W := V.filter fun k => k%2^(height n/3)=x%2^(height n/3)
  have Z (k) (K : k∈W) := P k (mem_filter.mp K).1
  have G := ForestOddCutInj.inj (V:=W) (p:=o) (m.trans T) le pay
    (fun _ r _ s => (mem_filter.mp r).2.trans (mem_filter.mp s).2.symm)
    (fun k K => upper k (mem_filter.mp K).1) (fun k K => ⟨(Z k K).1,(Z k K).2.1⟩)
  exact G (mem_filter.mpr ⟨a,rfl⟩) (mem_filter.mpr ⟨b,congrArg Prod.fst e.symm⟩)
    (congrArg Prod.snd e)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestOddProduct.product, #[`ForestOddTight.price,`ForestOddTight.room,
       `ForestOddCut.cut,`ForestOddCutInj.inj,`Finset.card_image_of_injOn])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestOddProduct
