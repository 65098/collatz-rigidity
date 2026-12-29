-- Lean 4.30.0-rc2. All pairs, free choice of the other table and the two extra columns.
import IslandPortRatioJumpPack
open IslandPortRatioJumpDiv IslandPortRatioJumpRadius IslandPortRatioFineJoint
namespace IslandPortRatioJumpFamily
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardLinkJumpSafe GuardLinkJumpBatch GuardLinkJump ForestJointSafe
open IslandPortRatioPalette IslandPortRatioRelay StripNearTest StripPoolAfter
open GuardDualSlope IslandPortRatioPoolWord Finset Classical
noncomputable section
variable {n : ℕ}
theorem family {f : ℕ → Sample n} {E Z W : Finset ℕ} {d : ℕ}
    (a : 2^128≤n) (D : height n/20000≤d)
    (p : ∀ i∈E, real (F f i)) (k : ∀ i∈E,∀ j∈E,key (F f i)=key (F f j))
    (h : Joint f E Z W d) {K : ℕ} (c : Complex f E W K) :
    ∃ r : ℕ → ℕ → ℕ, (∀ x∈W, RowsAt f x E (r x) ∧ ∀ i∈E,∀ j b,∀ z,
      (z∈Z ∧ z∈shell n ∨ ∃ l, l ≤ i ∧ z∈lot (f l)) →
      Strong n z (out (atRow (F f i) (r x i)) j b)) ∧
    ∀ i∈E,∃ C : Finset (Col n), n/2^100<C.card ∧
      ∀ j∈C,∀ b : Bool,∀ T⊆W,∀ M : ℕ,0<M →
       (∀ x∈T,∀ y∈T,x≠y →
        ∃ q∈E,∃ l∈C,∃ z∈C, M≤price (F f i) j l z b ∧
        ∀ a∈({j,l,z} : Finset (Col n)),
          changeAt (F f i) (F f q) (r x i) (r y i) (r x q) (r y q) a b) →
       T.card ≤ 2^(height n-K)/M+1 := by
  obtain ⟨r,g,u⟩ := ForestJumpUniform.uniform a D p k h
  refine ⟨r,g,?_⟩
  intro i e
  obtain ⟨C,t,U⟩ := u i e
  refine ⟨C,t,?_⟩
  intro j J b T sub M pos H
  have ct : Complex f E T K := fun _ X _ Y => c _ (sub X) _ (sub Y)
  apply IslandPortRatioJumpPack.pack e (p i e) ct (fun x => r x i)
    (fun x X => ⟨((g x (sub X)).1.1 i e).1,((g x (sub X)).1.1 i e).2.1⟩) j b pos
  intro x X y Y ne
  obtain ⟨q,Q,l,L,z,Z0,m,B⟩ := H x X y Y ne
  refine ⟨l,z,m,?_,?_⟩
  · obtain ⟨v,w,V,A,R,S⟩ := U j J l L b x (sub X) y (sub Y)
    exact ⟨v,w,V,A,R,(S q Q (B j (by simp))).mp (B l (by simp))⟩
  obtain ⟨v,w,V,A,R,S⟩ := U j J z Z0 b x (sub X) y (sub Y)
  exact ⟨v,w,V,A,R,(S q Q (B j (by simp))).mp (B z (by simp))⟩
#print axioms family
end
end IslandPortRatioJumpFamily
