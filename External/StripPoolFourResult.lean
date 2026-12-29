-- Lean 4.30.0-rc2. Based on IslandPortRatioAbsoluteFour.forced.
-- Retain the original ordered history and the combined cap before choosing a pivot.
import StripPoolFour
namespace StripPoolFourResult
open IslandPortRatioOrdered StripPoolFour
open GuardLinkQuietGrid GuardLinkQuietActive GuardLinkQuietBound GuardLinkJumpNetwork GuardLinkJumpBox
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open ForestJointSafe IslandPortRatioPalette IslandPortRatioRelay StripNearTest StripPoolAfter
open GuardDualSlope IslandPortRatioPoolWord Finset Classical GuardLinkJumpExtreme
open StripPoolPolicy IslandPortRatioFineJoint IslandPortRatioFinePack StripPoolOnline
open Filter GateTest
noncomputable section

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, 2^128≤n ∧ ∃ (f : ℕ → Sample n) (E : Finset ℕ),
      Ordered (count n) (fun _ => True) f ∧ E⊆range (count n) ∧ E.card=4 ∧
      (∀ i∈E,real (F f i)) ∧ (∀ i∈E,∀ j∈E,key (F f i)=key (F f j)) ∧
      ∀ Z : Finset ℕ,Z.card≤2^budget n 3 →
      ∃ (W : Finset ℕ) (r : ℕ → ℕ → ℕ) (C : Finset (Col n)),
        Joint f E Z W (height n/20000) ∧ Complex f E W 0 ∧
        (∀ x∈W, RowsAt f x E (r x)) ∧ n/2^100<C.card ∧
        (∀ x∈W,∀ j∈E,∀ l b,∀ z,
          (z∈Z ∧ z∈shell n ∨ ∃ t, t ≤ j ∧ z∈lot (f t)) →
          Strong n z (out (atRow (F f j) (r x j)) l b)) ∧
        Limit f E W r ∧ ∀ m∈E,∀ pivot : Arm n,
        ∃ i∈E,∃ j∈E,i≠j ∧ ∃ A⊆W,∃ B⊆W,Disjoint A B ∧
          2^(86*height n/100)≤A.card ∧ 2^(86*height n/100)≤B.card ∧
          (∀ x∈A,∀ y∈B,∀ l∈C,∀ b,¬jumps f r x y i j l b) ∧
          Grid f r E A B ∧ Rules f r E W (height n/20000) ∧
          ∀ x∈A∪B,∀ y∈A∪B,∀ t : Arm n,
            |GuardLinkQuietDen.L f r m pivot t x-GuardLinkQuietDen.L f r m pivot t y| <
              GuardLinkQuietDen.den (F f m) pivot t := by
  apply (IslandPortRatioFineResult.forced bad).mono
  rintro n ⟨a,h⟩
  obtain ⟨f,V,o,_,s,_,k,i,_,g⟩ := h _ (StripPoolRank.legal a)
  obtain ⟨E,e,c,m,_,_,_,u⟩ := g 3 (by decide)
  have p : ∀ i∈E,real (F f i) := fun i v => peerReal (o.1 i (mem_range.mp (s (e v)))).1.1
  have q := fun i v j t => k i (e v) j (e t)
  refine ⟨a,f,E,o,e.trans s,c,p,q,?_⟩
  intro Z z
  obtain ⟨_,_,_,_,U⟩ := u Z z
  obtain ⟨L,H,K⟩ := ForestQuietBudget.budget a
  obtain ⟨W,_,w,J,D⟩ := U 0 _ (87*height n/100) (Nat.zero_le _) L (by rw [c];exact H)
  obtain ⟨r,G,R,C,b,F⟩ := GuardLinkQuietSelect.select a le_rfl c p q J
  let M := 2^(86*height n/100+8*(n+1))
  have mp : 0<M := Nat.two_pow_pos _
  refine ⟨W,r,C,J,D,fun x t => (G x t).1,b,fun x t => (G x t).2,?_,?_⟩
  · apply StripPoolFour.limit a o (e.trans s) p D (fun x t => (G x t).1)
    exact fun x X i I j b k K z Z0 => (G x X).2 i I j b z (Or.inr ⟨k,K,Z0⟩)
  intro table I pivot
  have room : 2^IslandPortRatioAbsoluteBins.cost n*(M*2)<W.card := by
    apply lt_of_le_of_lt _ w
    unfold M
    rw [←pow_succ,←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have := IslandPortRatioAbsoluteRows.tiny a
    have := (IslandPortRatioFine.room a).1
    omega
  obtain ⟨T,Q,big,O⟩ := IslandPortRatioAbsoluteBins.thin a (p table I) pivot
    (fun y => r y table) (fun y t => ((G y t).1.1 table I).1) room
  obtain ⟨X,x,rX⟩ := le_card_iff_exists_subset_card.mp (show M≤T.card by omega)
  have y : M≤(T \ X).card := by rw [card_sdiff_of_subset x];omega
  obtain ⟨j,j0,l,l0,ne,A,t,B,rB,hA,hB,H0,Z0⟩ := F X (x.trans Q) _ (sdiff_subset.trans Q)
    (card_pos.mp (mp.trans_eq rX.symm)) (card_pos.mp (mp.trans_le y))
  have lb (T : Finset ℕ) (u : M≤2^(8*(n+1))*T.card) : 2^(86*height n/100)≤T.card := by
    unfold M at u
    rw [pow_add,mul_comm] at u
    exact Nat.le_of_mul_le_mul_left u (Nat.two_pow_pos _)
  have A0 := lb A (rX.symm.le.trans hA)
  have B0 := lb B (y.trans hB)
  have dis : Disjoint A B := disjoint_left.mpr (fun _ a b => (mem_sdiff.mp (rB b)).2 (t a))
  have sub : A∪B⊆T := union_subset (t.trans x) (rB.trans sdiff_subset)
  exact ⟨j,j0,l,l0,ne,A,(t.trans x).trans Q,B,(rB.trans sdiff_subset).trans Q,
    dis,A0,B0,Z0,H0,R,fun x X y Y t => O x (sub X) y (sub Y) t⟩
#print axioms forced
end
end StripPoolFourResult

