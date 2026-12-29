-- Lean 4.30.0-rc2. Joint actual Strong across different rows and a given external list.
import GuardLinkFlowAvoid
import IslandPortRatioFinePack
namespace GuardLinkFlowThin
open GuardLinkFlowAvoid
open ForestGateFamily ForestPoolPairs GuardLinkJumpBox GuardLinkQuietSpread
open ForestRatioActive Finset Classical StripTriStamp GuardLinkFlowCost
open IslandPortRatioPalette IslandPortRatioLotMask StripPoolAfter StripNearTest StripPreSpan StripPoolCharge
noncomputable section
variable {n : ℕ}
theorem thin (a : 2^128≤n) {Z : Finset ℕ} (z : Z.card≤keep n)
    (S : ℕ → Finset ℕ) (size : ∀ t,(S t).card ≤ (n+1)*2)
    (shell0 : ∀ t<big n,∀ x∈S t,2^(height n-1)≤x ∧ x<2^height n)
    (inj : ∀ i<big n,∀ j<big n,∀ x∈S i,x∈S j → i=j) :
    ∃ f : ℕ → ℕ, (∀ i<keep n,f i<big n ∧ ∀ x∈S (f i),x∈shell n ∧ ∀ w∈Z,w∈shell n → Strong n w x) ∧
      ∀ i<keep n,∀ j<keep n,i≠j → ∀ x∈S (f i),∀ y∈S (f j),Strong n x y := by
  let P := fun t => t<big n ∧ ∀ x∈S t,x∈shell n ∧ ∀ w∈Z,w∈shell n → Strong n w x
  have pick0 (U : Finset ℕ) (u : U.card≤keep n*((n+1)*2)) :
      ∃ t,P t ∧ (S t).card≤(n+1)*2 ∧ ∀ w∈U,∀ x∈S t,w∈shell n → x∈shell n → Strong n w x := by
    obtain ⟨t,T,h⟩ := pick S _ (cost a ((card_union_le Z U).trans (Nat.add_le_add z u))) inj
    have good (x) (X : x∈S t) : x∈shell n ∧ ∀ w∈Z∪U,w∈shell n → Strong n w x := by
      have ⟨l,r⟩ := shell0 t T x X
      have ⟨e,b⟩ := not_or.mp (mt mem_insert.mpr (h x X))
      have s : x∈shell n := mem_Ioc.mpr ⟨lt_of_le_of_ne l (Ne.symm e),r.le⟩
      have := high a
      exact ⟨s,fun w W v => GuardLinkFlowAvoid.clear (by omega) W v s b⟩
    exact ⟨t,⟨T,fun x X => ⟨(good x X).1,fun w W => (good x X).2 w (mem_union_left _ W)⟩⟩,
      size t,fun w W x X v _ => (good x X).2 w (mem_union_right _ W) v⟩
  obtain ⟨f,h,q⟩ := ForestPoolPack.pack S P (fun w x => w∈shell n → x∈shell n → Strong n w x)
    (fun _ _ g i j => StripPoolAfter.symm (g j i)) (keep n) ((n+1)*2) _ le_rfl pick0
  exact ⟨f,h,fun i I j J e x X y Y => q i I j J e x X y Y ((h i I).2 x X).1 ((h j J).2 y Y).1⟩
#print axioms thin
end
end GuardLinkFlowThin
