import ForestTernarySpread
import ForestTernaryBill
import ForestTernaryLoss
namespace ForestTernaryResult
open ForestGateFamily GuardDualTable Finset Classical GuardLinkFlowReal ForestGridSize
open IslandPortRatioRelayDrop ForestGridResult FloorVisits CrossScale Clock24
open IslandPortRatioDirectPack ForestTreeCells IslandPortRatioRelayMatch ForestTernarySync
open ForestTreeResult ForestGridDelay Filter GateTest IslandPortRatioGroupLayer IslandPortRatioGroupJoint
variable {n b c i : ℕ} {D : ℕ → Data n} {U : Finset ℕ}

def Digits (D : ℕ → Data n) (A : Finset ℕ) (i b c : ℕ) :=
  ∀ j d,let X := fun x => mark c (D x) j d
        (∀ k≤exponent n b c,3^k<(A.image (fun x => X x%3^k)).card*2^(68*height n/1000000)) ∧
        ∃ t≤5*height n,∃ q,
          (∀ x∈A,Landing (2^b) (X x) (mark b (D i) j d) t ∧ odds (X x) t=q) ∧
          ∀ x∈A,∀ y∈A,x≠y →
            OddCharge.loss (X x) t%3^q=OddCharge.loss (X y) t%3^q ∧
            OddCharge.loss (X x) t%3^(q+exponent n b c)≠OddCharge.loss (X y) t%3^(q+exponent n b c)

theorem digits (a : 2^128≤n) (gap : b+35*height n/1000000≤c)
    (u : c≤IslandPortRatioRelayTop.top n) (big : 2^(c-(b+35*height n/1000000))<U.card)
    (h : Layer D U i b c) : Digits D U i b c := by
  intro j d X
  obtain ⟨t,T,q,H,g⟩ := h j d
  constructor
  · intro k K
    have v := ForestTernarySpread.many a gap big X g K
    have w := ForestTernaryBill.bill a (by omega : b≤c) u
    apply Nat.lt_of_mul_lt_mul_right (a:=3^(exponent n b c-k))
    rw [←pow_add,Nat.add_sub_of_le K,mul_right_comm]
    exact lt_of_le_of_lt (w.trans (by
      rw [←pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)))
      (Nat.mul_lt_mul_of_pos_right v (Nat.two_pow_pos _))
  refine ⟨t,T,q,H,?_⟩
  intro x L y R ne
  exact ForestTernaryLoss.digits ((H x L).1.1.trans (H y R).1.1.symm)
    (H x L).2 (H y R).2 (fun E => ne (g L R E))

def Pattern (D : ℕ → Data n) (U : Finset ℕ) :=
  (∀ b,stop n≤b → b≤IslandPortRatioRelayTop.top n → ∀ i∈U,∀ j d,mark b (D i) j d%3≠0) ∧
  ∀ i∈U,∀ b c,stop n≤b → b+35*height n/1000000≤c → c≤IslandPortRatioRelayTop.top n →
    ∃ A⊆cell D U b i,2^(c-(b+35*height n/1000000))<A.card ∧ Layer D A i b c ∧ Digits D A i b c

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ ∃ D : ℕ → Data n,Pool D ∧
      ∃ V F G,Structure D V F G ∧ TogetherAt D V F ∧
        ∃ W⊆V,Window D W ∧ ForestGateOrder.Nested D W F ∧
          ∃ U⊆W,2^(width n-1)<U.card ∧ Branches D U ∧ Lists D U ∧ Tree D U ∧ Pattern D U ∧
            ∃ A⊆U,2^(13*height n/1000000)<A.card ∧ Apart D A := by
  apply (ForestGridResult.forced bad).mono
  rintro n ⟨a,D,p,r,V,F,G,h,g,W,w,m,f,U,u,d,e,L⟩
  have s := u.trans (w.trans h.1)
  refine ⟨a,D,p,V,F,G,h,g,W,w,m,f,U,u,d,e,lists a p r s e,?_,?_,L⟩
  · intro i I b c l gap v
    refine ⟨?_,ForestTreeCard.bounds a p r s e l gap v I⟩
    intro A H
    obtain ⟨k,K,rfl⟩ := mem_image.mp H
    exact ForestTreeLevels.child e l (by omega) (by omega) K
  refine ⟨fun _ l v _ I => ForestTernaryUnit.unit a p r s e l v I,?_⟩
  intro i I b c l gap v
  obtain ⟨A,X,B,H⟩ := ForestTernarySync.sync a p r s e l gap v I
  exact ⟨A,X,B,H,digits a gap v B H⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTernaryResult.digits, #[`ForestTernarySpread.many,`ForestTernaryBill.bill,`ForestTernaryLoss.digits]),
      (`ForestTernaryResult.forced, #[`ForestGridResult.forced,`ForestTreeResult.lists,`ForestTreeCard.bounds,
        `ForestTreeLevels.child,`ForestTernaryUnit.unit,`ForestTernarySync.sync,`ForestTernaryResult.digits])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestTernaryResult
