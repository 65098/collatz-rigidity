import ForestOddPack
import ForestOddMaskSelect
import ForestOddMaskLag

namespace ForestOddLinear
open ForestGateFamily FloorVisits Clock24 CrossScale Finset Filter GateTest
open ForestOddMask ForestOddMaskLag IslandPortRatioRelayDrop

def Many (n t q x y : ℕ) :=
  ∃ A⊆range q,height n/2000<A.card ∧ ∀ i∈A,Late n t i x y

theorem direction {n t q z x y : ℕ}
    (X : Landing (2^(stop n)) x z t) (Y : Landing (2^(stop n)) y z t)
    (E : odds x t=q) (F : odds y t=q) (p : x%2^(height n/3)=y%2^(height n/3))
    (B : height n/1000 < (changed (height n/2) (2^t*z) t q x y).card) :
    Many n t q x y ∨ Many n t q y x := by
  classical
  let A := changed (height n/2) (2^t*z) t q x y
  have sub : A⊆range q := filter_subset ..
  have g (i) (I : i∈A) := lag X Y E F p I
  let f := fun i => Late n t i x y
  have size := card_filter_add_card_filter_not (s:=A) f
  change height n/1000<A.card at B
  by_cases l : height n/2000<(A.filter f).card
  · exact Or.inl ⟨_,(filter_subset _ _).trans sub,l,fun _ I => (mem_filter.mp I).2⟩
  refine Or.inr ⟨A.filter (fun i => ¬f i),(filter_subset _ _).trans sub,by omega,?_⟩
  intro i I
  exact (g i (mem_filter.mp I).1).resolve_left (mem_filter.mp I).2

def Linear (n : ℕ) :=
  ∃ V : Finset ℕ,2^(height n/5)<V.card ∧ ∃ t≤5*height n,∃ q z,
    (∀ x∈V,x≤2^(IslandPortRatioRelayTop.top n) ∧ Landing (2^(stop n)) x z t ∧ odds x t=q) ∧
    ∀ x∈V,∀ y∈V,x≠y →
      (∀ i<height n/3,run x i%2=run y i%2) ∧
      height n/1000<(changed (height n/2) (2^t*z) t q x y).card ∧
      (Many n t q x y ∨ Many n t q y x)

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ Linear n := by
  apply (ForestOddPack.full bad).mono
  rintro n ⟨h,D,p,V,F,G,S,g,W,w,m,f,U,u,d,e,L,T,P,R,H,_⟩
  obtain ⟨A,B,t,v,q,z,Y,J,K⟩ := ForestOddPack.packBound h R H
    (card_pos.mp ((Nat.two_pow_pos _).trans d)) 0 false
  obtain ⟨C,c,b,Q⟩ := ForestOddMaskSelect.select h B v Y J K
  refine ⟨h,C,b,t,v,q,z,fun x I => ⟨K x (c I),Y x (c I)⟩,?_⟩
  intro x I y Z ne
  have pxy := J x (c I) y (c Z)
  have dist := Q x I y Z ne
  exact ⟨fun i l => (ForestMixedPrefix.prefix pxy i l.le).2 l,dist,
    direction (Y x (c I)).1 (Y y (c Z)).1 (Y x (c I)).2 (Y y (c Z)).2 pxy dist⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestOddLinear.direction, #[`ForestOddMaskLag.lag]),
      (`ForestOddLinear.forced, #[`ForestOddPack.full,`ForestOddPack.packBound,`ForestOddMaskSelect.select,`ForestMixedPrefix.prefix,`ForestOddLinear.direction])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestOddLinear
