-- Lean 4.30.0-rc2. Adapt ForestLotDigits to terminal-only packing with polynomial loss.
import IslandPortRatioDirectPack
namespace IslandPortRatioDirectDigits
open ForestGateFamily StripPreSpan Finset Classical GuardDualTable StripNearTest StripFuzzySpan
open IslandPortRatioDirectCost IslandPortRatioDirectAvoid GuardDualSlope Filter GateTest
open IslandPortRatioDirectPack GuardLinkOrbitTail GuardLinkOrbitCover ForestTernaryCut
open CrossScale GuardLinkFlowReal
noncomputable section
variable {n k x y z v d t A : ℕ}
theorem separate (L : Tail n k x z d) (R : Tail n k y v t)
    (h : ¬Around z v (tol n)) (a : 3^k+2^A*k≤2^A*(tol n-1)) :
    label A x d≠label A y t := by
  intro e
  obtain ⟨l,u⟩ := interval L A
  obtain ⟨b,c⟩ := interval R A
  rw [e] at l u
  have w := a.trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  apply h
  constructor <;> apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos A) <;>
    linarith only [l,u,b,c,w]
def Digits (D : ℕ → Data n) (k : ℕ) :=
  (∀ i<sizeN n,∀ j b,∃ h d,h+d=clock (D i) j b ∧ bits n≤d ∧
    Tail n k (run (source (D i) j b) h) (GuardDualSlope.out (D i) j b) d) ∧
  ∀ (Y Z T : ℕ → ℕ), (∀ i<sizeN n,∃ j b,GuardDualSlope.out (D i) j b=Z i) →
    (∀ i<sizeN n,Tail n k (Y i) (Z i) (T i)) →
    let F := fun i => Y i/2^(T i-bits n)
    (∀ i<sizeN n,bits n≤T i ∧ F i<2^bits n) ∧ ((range (sizeN n)).image F).card=sizeN n
theorem digits (a : 2^128≤n) {D : ℕ → Data n} (h : Pool D) :
    ∃ k≤height n,2^height n<3^k ∧ 3^k≤3*2^height n ∧ Digits D k := by
  obtain ⟨k,b,p,q,r⟩ := ForestTernaryCut.cut a
  have A : bits n≤height n := by
    have := (StripPoolRates.room a).1
    unfold bits StripPreSpan.g;omega
  refine ⟨k,b,p,q,?_,?_⟩
  · intro i I j c
    obtain ⟨x,d,e,L⟩ := realTail a (h.1 i I).1 j c (show k≤2*height n by omega)
    exact ⟨x,d,e,(ForestTailBlock.read L p A).1,L⟩
  intro Y Z T z L F
  refine ⟨fun i I => ⟨(ForestTailBlock.read (L i I) p A).1,
    (ForestTailBlock.read (L i I) p A).2.2⟩,?_⟩
  apply Eq.trans _ (card_range _)
  apply card_image_of_injOn
  intro i I j J eq
  have u := mem_range.mp I
  have v := mem_range.mp J
  by_contra ne
  have sep : ¬Around (Z i) (Z j) (tol n) := by
    obtain ⟨l,c,e⟩ := z i u
    obtain ⟨m,d,g⟩ := z j v
    rw [←e,←g]
    exact h.2 i u j v ne l c m d
  apply separate (L i u) (L j v) sep r
  rw [(ForestTailBlock.read (L i u) p A).2.1,(ForestTailBlock.read (L j v) p A).2.1]
  exact eq
theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ 2^bits n < (sizeN n+1)*((n+1)*2)*bill n*64 ∧
      ∃ D : ℕ → Data n, Pool D ∧ ∃ k≤height n,2^height n<3^k ∧ 3^k≤3*2^height n ∧ Digits D k := by
  apply (IslandPortRatioDirectAvoid.forced bad).mono
  intro n a
  obtain ⟨D,h⟩ := pack a
  exact ⟨a.1,gap n,D,h,digits a.1 h⟩
#print axioms forced
end
end IslandPortRatioDirectDigits
