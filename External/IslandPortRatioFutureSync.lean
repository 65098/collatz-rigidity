-- Lean 4.30.0-rc2. Nested common partners. Both original and deeper first-landing clocks.
import IslandPortRatioFuturePrice
namespace IslandPortRatioFutureSync
open ForestGateFamily GuardDualTable IslandPortRatioFutureScale IslandPortRatioDirectPack
open IslandPortRatioFutureArm IslandPortRatioFutureCode IslandPortRatioFuturePrice
open IslandPortRatioFutureAvoid IslandPortRatioDirectDigits GuardLinkFlowReal
open Finset Classical Filter GateTest CrossScale Clock24
noncomputable section
variable {n : ℕ}
theorem pigeon {α : Type} [Fintype α] {S : Finset ℕ} {m : ℕ} (F : ℕ → α)
    (h : Fintype.card α*m<S.card) :
    ∃ V⊆S,m<V.card ∧ ∀ i∈V,∀ j∈V,F i=F j := by
  let W := fun c => S.filter (fun i => F i=c)
  have G : ∃ c,m<(W c).card := by
    by_contra! t
    have sub : S⊆univ.biUnion W := fun i I => mem_biUnion.mpr ⟨_,mem_univ _,mem_filter.mpr ⟨I,rfl⟩⟩
    apply h.not_ge
    rw [←card_univ,←smul_eq_mul]
    exact (card_le_card sub).trans (card_biUnion_le.trans (sum_le_card_nsmul _ _ _ (fun c _ => t c)))
  obtain ⟨c,u⟩ := G
  exact ⟨_,filter_subset ..,u,fun _ I _ J => (mem_filter.mp I).2.trans (mem_filter.mp J).2.symm⟩
def Opposite (D : ℕ → Data n) (V : Finset ℕ) :=
  ∀ i∈V,∀ j∈V,∀ l m,∀ p q : ℕ,run ((D i).z l) p≠run ((D j).v m) q
def Nested (D : ℕ → Data n) :=
  ∃ V⊆range (sizeN n),2^(2015*height n/10000)<V.card ∧ Opposite D V ∧
    ∃ t : Times n,(∀ i∈V,∀ j∈V,Together (D i) (D j) t) ∧
    ∃ U⊆V,2^(84*height n/1000)<U.card ∧
    ∃ u : Times n,∀ i∈U,∀ j∈U,GuardLinkMergeCode.Together (D i) (D j) u
theorem nested (a : 2^128≤n) {D : ℕ → Data n} (o : Pool D) (h : ∀ i<sizeN n,Stable (D i)) :
    Nested D := by
  let S := range (sizeN n)
  have ok (i) (I : i∈S) := (o.1 i (mem_range.mp I)).1
  have low0 (i) (I : i∈S) (j : Fin (n+1)) (b : Bool) : run (out (D i) j b) (height n)≤2^low n :=
    IslandPortRatioFutureDrop.drop a (h i (mem_range.mp I) j b)
      (mem_Ioc.mp (StripPoolFour.inside a (ok i I) j b)).2
  have G (i) (I : i∈S) : ForestLotDescent.Good (D i) := by
    intro j b
    exact ⟨_,le_rfl,(low0 i I j b).trans (Nat.pow_le_pow_right (by decide) (by unfold low;omega))⟩
  choose! T r using fun i (I : i∈S) (j : Fin (n+1)) (b : Bool) =>
    hit (D:=D i) (fun k c => ⟨_,le_rfl,low0 i I k c⟩) j b
  choose! R s using fun i (I : i∈S) (j : Fin (n+1)) (b : Bool) => GuardLinkMergeArm.hit (G i I) j b
  obtain ⟨V,v,l,e⟩ := pigeon (S:=S) (fun i => key (D i) (T i))
    (by rw [show S=range (sizeN n) from rfl,card_range];exact (room a).1)
  obtain ⟨z,Z⟩ := card_pos.mp ((Nat.two_pow_pos _).trans l)
  have time (i) (I : i∈V) (j) (b) : T z j b=T i j b := by
    have m := congrArg (fun x : Key n => (x.2.2 j b).1.val) (e z Z i I)
    change T z j b%(2*M n)=T i j b%(2*M n) at m
    have q : height n<2*M n := by
      have := Nat.pow_le_pow_left (by omega : n+1≤n+2) 6
      unfold height M;omega
    rwa [Nat.mod_eq_of_lt ((r z (v Z) j b).1.trans_lt q),
      Nat.mod_eq_of_lt ((r i (v I) j b).1.trans_lt q)] at m
  have pair (i) (I : i∈V) (j) (J : j∈V) : Together (D i) (D j) (T z) := by
    rw [show T z=T i from funext fun k => funext (time i I k)]
    exact decode a (ok i (v I)) (ok j (v J)) (r i (v I)) (r j (v J)) (e i I j J)
  refine ⟨V,v,l,?_,T z,pair,?_⟩
  · intro i I j J l m p q eq
    obtain ⟨_,_,_,_,_,_,yes,_⟩ := (ok i (v I)).2 l
    obtain ⟨_,_,_,_,_,_,_,no⟩ := (ok j (v J)).2 m
    have y := (WordCover.reach _ p).mp yes
    rw [eq] at y
    exact no ((WordCover.reach _ q).mpr y)
  obtain ⟨U,u,b,c⟩ := pigeon (fun i => rest (D i) (R i)) ((room a).2.trans_lt l)
  obtain ⟨w,W⟩ := card_pos.mp ((Nat.two_pow_pos _).trans b)
  refine ⟨U,u,b,R w,?_⟩
  intro i I j J
  have keyeq (i) (I : i∈U) (j) (J : j∈U) :=
    recover (pair i (u I) j (u J)).2.1 (c i I j J)
  have eq : R w=R i := by
    funext k b
    have m := congrArg (fun x : GuardLinkMergeCode.Key n => (x.2.2 k b).1.val) (keyeq w W i I)
    change R w k b%(2*M n)=R i k b%(2*M n) at m
    have q : height n<2*M n := by
      have := Nat.pow_le_pow_left (by omega : n+1≤n+2) 6
      unfold height M;omega
    rwa [Nat.mod_eq_of_lt ((s w (v (u W)) k b).1.trans_lt q),
      Nat.mod_eq_of_lt ((s i (v (u I)) k b).1.trans_lt q)] at m
  rw [eq]
  exact GuardLinkMergeCode.decode a (ok i (v (u I))) (ok j (v (u J)))
    (s i (v (u I))) (s j (v (u J))) (keyeq i I j J)
#print axioms nested
end
end IslandPortRatioFutureSync
