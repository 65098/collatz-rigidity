-- Lean 4.30.0-rc2. A legal history policy with Shield on all selected nonpivot rows.
import IslandPortRatioLotShield
namespace IslandPortRatioLotUnion
open GuardDualTable GuardLinkFan ForestGateFamily Finset Classical GateTest Filter GuardDualSlope
open StripPoolFork StripPoolSample StripPoolPolicy StripPoolOnline ForestPoolPairs
open IslandPortRatioPoolWord IslandPortRatioFinePack StripPoolShield StripPoolShieldHistory
noncomputable section
variable {n : ℕ}
open IslandPortRatioLotShield StripPoolShieldCap StripNearTest
def origin (P : Sample n) (z : ℕ) :=
  ∃ i∈rows (peer P.1), (pivot P.1,i)∈P.2 ∧ out (atRow (peer P.1) i) 0 false=z
theorem localSet (a : 2^128≤n) {P : Sample n} (v : Valid P) (d : Done (policy n) P) :
    ∃ S⊆lot P,S.card=num n ∧ (∀ z∈S,origin P z) ∧
      ∀ z∈S,∀ w∈S,z≠w → Shield n z w := by
  obtain ⟨U,u,c,h,e⟩ := d
  let f := fun i => out (atRow (peer P.1) i) 0 false
  have m (i) (I : i∈U) : (pivot P.1,i)∈P.2 := by
    have t := congrArg Prod.snd e
    rw [t]
    exact mem_image_of_mem _ (mem_insert_of_mem I)
  have s (i) (I : i∈U) (j) (J : j∈U) (ne : i≠j) : Shield n (f i) (f j) :=
    h i I j J ne 0 false 0 false
  have inj : Set.InjOn f U := by
    intro i I j J eq
    by_contra ne
    have k := (s i I j J ne).1.1
    rw [eq] at k
    exact k ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩
  refine ⟨U.image f,?_,(card_image_of_injOn inj).trans c,?_,?_⟩
  · intro z Z
    obtain ⟨i,I,rfl⟩ := mem_image.mp Z
    exact IslandPortRatioLot.selected a v (m i I) 0 false
  · intro z Z
    obtain ⟨i,I,rfl⟩ := mem_image.mp Z
    exact ⟨i,u I,m i I,rfl⟩
  intro z Z w W ne
  obtain ⟨i,I,rfl⟩ := mem_image.mp Z
  obtain ⟨j,J,rfl⟩ := mem_image.mp W
  exact s i I j J (fun e => ne (congrArg f e))
theorem pool (a : 2^128≤n) {f : ℕ → Sample n} (o : History (count n) f)
    (ch : Chose (rule n) f (count n)) (U : Finset ℕ) (u : U⊆range (count n)) :
    ∃ S : Finset ℕ,S.card=U.card*num n ∧
      (∀ z∈S,∃ i∈U,z∈lot (f i) ∧ origin (f i) z) ∧
      (∀ z∈S,z∈shell n) ∧ ∀ z∈S,∀ w∈S,z≠w → Shield n z w := by
  have b (i) (I : i∈U) := mem_range.mp (u I)
  choose! T t c h d using fun i (I : i∈U) =>
    localSet a (o.1 i (b i I)).1 (ch i (b i I))
  have g (i) (I : i∈U) (j) (J : j∈U) (ne : i≠j) (z) (Z : z∈T i) (w) (W : w∈T j) :=
    different o (b i I) (b j J) ne z (t i I Z) w (t j J W)
  refine ⟨U.biUnion T,?_,?_,?_,?_⟩
  · rw [card_biUnion]
    · rw [sum_congr rfl c];simp
    intro i I j J ne
    exact disjoint_left.mpr (fun z Z W => (g i I j J ne z Z z W).1.1
      ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩)
  · intro z Z
    obtain ⟨i,I,H⟩ := mem_biUnion.mp Z
    exact ⟨i,I,t i I H,h i I z H⟩
  · intro z Z
    obtain ⟨i,I,H⟩ := mem_biUnion.mp Z
    exact inside a (o.1 i (b i I)).1 (t i I H)
  intro z Z w W ne
  obtain ⟨i,I,H⟩ := mem_biUnion.mp Z
  obtain ⟨j,J,L⟩ := mem_biUnion.mp W
  by_cases e : i=j
  · subst j;exact d i I z H w L ne
  exact g i I j J e z H w L
#print axioms localSet
#print axioms pool
end
end IslandPortRatioLotUnion
