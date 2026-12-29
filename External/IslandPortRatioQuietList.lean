-- Lean 4.30.0-rc2, bridge ForestQuietForced. Post-selection, all representatives.
import ForestQuietForced
namespace IslandPortRatioQuietList
open ForestGateFamily ForestPoolPairs StripPoolSample StripPoolBlind
open GuardDualSlope StripFuzzySpan StripPreSpan StripPoolAfter StripNearTest
open IslandPortRatioPoolWord IslandPortRatioFineJoint Finset Classical
noncomputable section
variable {n k : ℕ} {f : ℕ → Sample n} {E W : Finset ℕ}
def At (f : ℕ → Sample n) (E : Finset ℕ) (x v : ℕ) :=
  ∃ i∈E,∃ s∈rows (F f i),word (atRow (F f i) s)=x ∧
    ∃ j b,out (atRow (F f i) s) j b=v
def struck (f : ℕ → Sample n) (E W Z : Finset ℕ) :=
  W.filter fun x => ∃ v, At f E x v ∧ ∃ z∈Z,Around z v (tol n-1)
theorem two (c : Complex f E W k) (Z : Finset ℕ) :
    (struck f E W Z).card≤Z.card*2 := by
  let U := struck f E W Z
  have pick : ∀ x∈U,∃ v z,At f E x v ∧ z∈Z ∧ Around z v (tol n-1) := by
    intro x h
    obtain ⟨v,r,z,t,g⟩ := (mem_filter.mp h).2
    exact ⟨v,z,r,t,g⟩
  choose! v z a t g using pick
  let tag : ℕ → ℕ × Bool := fun x => (z x,decide (v x≤z x))
  have h : Set.InjOn tag U := by
    intro x X y Y e
    by_contra ne
    obtain ⟨i,I,s,S,w,j,b,d⟩ := a x X
    obtain ⟨l,L,u,V,m,r,q,o⟩ := a y Y
    have M := ((c x (mem_filter.mp X).1 y (mem_filter.mp Y).1 ne i I l L s S u V w m j b).1 r q).1
    rw [d,o] at M
    apply M
    have eq : z x=z y := congrArg Prod.fst e
    have b0 : decide (v x≤z x)=decide (v y≤z y) := congrArg Prod.snd e
    have a0 := g x X
    have a1 := g y Y
    unfold Around at *
    by_cases p : v x≤z x
    · have := of_decide_eq_true (b0.symm.trans (decide_eq_true p));omega
    have := of_decide_eq_false (b0.symm.trans (decide_eq_false p));omega
  have sub : U.image tag ⊆ Z ×ˢ (univ : Finset Bool) :=
    image_subset_iff.mpr fun x X => mem_product.mpr ⟨t x X,mem_univ _⟩
  simpa only [card_image_of_injOn h,card_product,card_univ,Fintype.card_bool] using card_le_card sub
#print axioms two
end
end IslandPortRatioQuietList
