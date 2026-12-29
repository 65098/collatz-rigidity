-- Adapted from IslandPortRatioAbsoluteOrdered to preserve the seeded upper endpoint exclusion.
import ForestSeedJoint
import IslandPortRatioAbsoluteOrdered
namespace ForestSeedOrdered
open GuardLinkQuietGrid GuardLinkQuietActive GuardLinkQuietBound GuardLinkJumpNetwork GuardLinkJumpBox
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open ForestJointSafe IslandPortRatioPalette IslandPortRatioRelay StripNearTest StripPoolAfter
open GuardDualSlope IslandPortRatioPoolWord Finset Classical GuardLinkJumpExtreme
open StripPoolPolicy IslandPortRatioFineJoint IslandPortRatioFinePack StripPoolOnline
open Filter GateTest IslandPortRatioOrdered StripPoolVisit StripPoolDynamic
noncomputable section

def Result {n : ℕ} (pol : Rule n) :=
  ∃ (f : ℕ → Sample n) (V : Finset ℕ), Ordered (count n) (fun _ => True) f ∧
    Chose pol f (count n) ∧ (∀ i<count n,∀ z∈lot (f i),z+(StripPreSpan.tol n-1)<2^height n) ∧ V⊆range (count n) ∧ 2^(46*height n/1000)<V.card ∧
    (∀ i∈V,∀ j∈V,key (F f i)=key (F f j)) ∧
    ∃ E⊆V,E.card=4 ∧ (∀ i∈E,real (F f i)) ∧
      (∀ U⊆range (count n),∀ D,Narrow n D → ∀ a,
        (∀ i∈U,∃ z∈lot (f i),Hits n D z a) → U.card≤2) ∧
      ∃ Y : Finset ℕ,2^IslandPortRatioFinePack.large n 3<Y.card ∧
      ∀ Z : Finset ℕ,Z.card≤2^budget n 3 →
      ∃ (W : Finset ℕ) (r : ℕ → ℕ → ℕ) (C : Finset (Col n)),
        W⊆Y ∧ 2^(87*height n/100)<W.card ∧ Joint f E Z W (height n/20000) ∧ Complex f E W 0 ∧
        (∀ x∈W, RowsAt f x E (r x)) ∧ n/2^100<C.card ∧
        (∀ x∈W,∀ j∈E,∀ l b,∀ z,
          (z∈Z ∧ z∈shell n ∨ ∃ t, t ≤ j ∧ z∈lot (f t)) →
          Strong n z (out (atRow (F f j) (r x j)) l b)) ∧
        ∀ m∈E,∀ pivots : Finset (Arm n),10000*pivots.card≤n →
        ∃ i∈E,∃ j∈E,i≠j ∧ ∃ A⊆W,∃ B⊆W,Disjoint A B ∧
          2^(86*height n/100)≤A.card ∧ 2^(86*height n/100)≤B.card ∧
          (∀ x∈A,∀ y∈B,∀ l∈C,∀ b,¬jumps f r x y i j l b) ∧
          Grid f r E A B ∧ Rules f r E W (height n/20000) ∧
          ∀ pivot∈pivots,∀ x∈A∪B,∀ y∈A∪B,∀ t : Arm n,
            |GuardLinkQuietDen.L f r m pivot t x-GuardLinkQuietDen.L f r m pivot t y| <
              GuardLinkQuietDen.den (F f m) pivot t
theorem build {n : ℕ} {pol : Rule n} (a : 2^128≤n) (h : ForestSeedJoint.Result pol) :
    Result pol := by
  obtain ⟨f,V,o,chosen,away,s,sz,k,i,_,g⟩ := h
  obtain ⟨E,e,c,m,Y,Y0,_,u⟩ := g 3 (by decide)
  have p : ∀ i∈E,real (F f i) := fun i v => peerReal (o.1 i (mem_range.mp (s (e v)))).1.1
  have q := fun i v j t => k i (e v) j (e t)
  refine ⟨f,V,o,chosen,away,s,sz,k,E,e,c,p,fun U S D d _ G => StripPoolDynamic.two a o S d G,
    Y,Y0,?_⟩
  intro Z z
  obtain ⟨Y1,Y2,_,_,U⟩ := u Z z
  obtain ⟨L,H,K⟩ := ForestQuietBudget.budget a
  obtain ⟨W,W0,w,J,D⟩ := U 0 _ (87*height n/100) (Nat.zero_le _) L (by rw [c];exact H)
  obtain ⟨r,G,R,C,b,F⟩ := GuardLinkQuietSelect.select a le_rfl c p q J
  let M := 2^(86*height n/100+8*(n+1))
  have mp : 0<M := Nat.two_pow_pos _
  refine ⟨W,r,C,W0.trans Y2,w,J,D,fun x t => (G x t).1,b,fun x t => (G x t).2,?_⟩
  intro table I pivots len
  have room : 2^(IslandPortRatioAbsoluteBins.cost n*pivots.card)*(M*2)<W.card := by
    apply lt_of_le_of_lt _ w
    unfold M
    rw [←pow_succ,←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    exact IslandPortRatioAbsoluteMany.room a _ len
  obtain ⟨T,Q,big,O⟩ := IslandPortRatioAbsoluteMany.many a (p table I) pivots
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
    dis,A0,B0,Z0,H0,R,fun i I x X y Y t => O i I x (sub X) y (sub Y) t⟩

end

open Lean in
run_cmd do
  let n := `ForestSeedOrdered.build
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Classical.choice,`Quot.sound].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`StripPoolDynamic.two,`ForestQuietBudget.budget,`GuardLinkQuietSelect.select,`IslandPortRatioAbsoluteMany.many] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestSeedOrdered
