-- Lean 4.30.0-rc2. Adaptive centres after all selections. One charge across A and B.
import IslandPortRatioQuietList
namespace IslandPortRatioQuietPost
open IslandPortRatioQuietList ForestGateFamily ForestPoolPairs StripPoolSample StripPoolBlind
open GuardDualSlope StripFuzzySpan StripPreSpan StripPoolAfter StripNearTest
open IslandPortRatioPoolWord IslandPortRatioFineJoint Finset Classical
noncomputable section
variable {n k : ℕ} {f : ℕ → Sample n} {E W A B : Finset ℕ}
def Clear (f : ℕ → Sample n) (E Z : Finset ℕ) (x : ℕ) :=
  ∀ v,At f E x v → ∀ z∈Z,z∈shell n → Strong n z v
theorem erase (a : 2^128≤n) (p : ∀ i∈E,real (F f i))
    (c : Complex f E W k) (Z : Finset ℕ) :
    ∃ D⊆W, D.card≤Z.card*factor n*2 ∧ ∀ x∈W,x∉D → Clear f E Z x := by
  refine ⟨struck f E W (extra n Z),filter_subset ..,(two c _).trans
    (Nat.mul_le_mul_right _ (StripPoolAfter.size n Z)),?_⟩
  intro x X bad v t z s l
  obtain ⟨i,I,r,R,_,j,b,w⟩ := id t
  have h := p i I
  have g := h.1.2.2.2.2.2.2.2.1 (F f i).v h.2.2
  have sh : v∈shell n := by
    rw [←w]
    exact (ForestPoolAvoid.far a g h.2.1 (mem_erase.mp R).2 j b).1
  apply StripPoolAfter.lift (by have := (IslandPortRatioFine.room a).1;omega) Z s l sh
  intro y m _ e
  exact bad (mem_filter.mpr ⟨X,v,t,y,m,e⟩)
theorem both (a : 2^128≤n) (p : ∀ i∈E,real (F f i))
    (c : Complex f E W k) (s : A⊆W) (t : B⊆W) (d : Disjoint A B)
    (Z : Finset ℕ) :
    ∃ U⊆A,∃ V⊆B,A.card+B.card≤U.card+V.card+Z.card*factor n*2 ∧
      (∀ x∈U, Clear f E Z x) ∧ (∀ y∈V, Clear f E Z y) := by
  obtain ⟨D,_,h,w⟩ := erase a p c Z
  refine ⟨A \ D,sdiff_subset,B \ D,sdiff_subset,?_,
    fun x X => w x (s (mem_sdiff.mp X).1) (mem_sdiff.mp X).2,
    fun y Y => w y (t (mem_sdiff.mp Y).1) (mem_sdiff.mp Y).2⟩
  have b := card_le_card_sdiff_add_card (s:=A∪B) (t:=D)
  rw [card_union_of_disjoint d,union_sdiff_distrib] at b
  exact b.trans (Nat.add_le_add (card_union_le ..) h)
#print axioms both
end
end IslandPortRatioQuietPost
