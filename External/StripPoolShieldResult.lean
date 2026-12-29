-- Lean 4.30.0-rc2. Same quantitative witnesses as AbsoluteOrdered with all suffix clocks free.
-- Adapted from IslandPortRatioAbsoluteOrdered and IslandPortRatioFineJoint.
import StripPoolShieldJoint
import StripPoolShieldWindow
namespace StripPoolShieldResult
open StripPoolShield StripPoolShieldHistory StripPoolShieldJoint
open GuardLinkQuietGrid GuardLinkQuietActive GuardLinkQuietBound GuardLinkJumpNetwork GuardLinkJumpBox
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open ForestJointSafe IslandPortRatioPalette IslandPortRatioRelay StripNearTest StripPoolAfter
open GuardDualSlope IslandPortRatioPoolWord Finset Classical GuardLinkJumpExtreme
open StripPoolPolicy IslandPortRatioFineJoint IslandPortRatioFinePack StripPoolOnline
open Filter GateTest IslandPortRatioOrdered StripPoolVisit StripPoolDynamic
noncomputable section

def Result {n : ℕ} (pol : Rule n) :=
  ∃ (f : ℕ → Sample n) (V : Finset ℕ), History (count n) f ∧
    Chose pol f (count n) ∧ V⊆range (count n) ∧ 2^(46*height n/1000)<V.card ∧
    (∀ i∈V,∀ j∈V,key (F f i)=key (F f j)) ∧
    ∃ E⊆V,E.card=4 ∧ (∀ i∈E,real (F f i)) ∧
      ∃ Y : Finset ℕ,2^IslandPortRatioFinePack.large n 3<Y.card ∧
      ∀ Z : Finset ℕ,Z.card≤2^budget n 3 →
      ∃ (W : Finset ℕ) (r : ℕ → ℕ → ℕ) (C : Finset (Col n)),
        W⊆Y ∧ 2^(87*height n/100)<W.card ∧ Joint f E Z W (height n/20000) ∧ Protected f E W 0 ∧
        (∀ x∈W, RowsAt f x E (r x)) ∧ n/2^100<C.card ∧
        (∀ x∈W,∀ j∈E,∀ l b,∀ z,
          (z∈Z ∧ z∈shell n ∨ ∃ t, t ≤ j ∧ z∈lot (f t)) →
          Shield n z (out (atRow (F f j) (r x j)) l b)) ∧
        ∀ m∈E,∀ pivots : Finset (Arm n),10000*pivots.card≤n →
        ∃ i∈E,∃ j∈E,i≠j ∧ ∃ A⊆W,∃ B⊆W,Disjoint A B ∧
          2^(86*height n/100)≤A.card ∧ 2^(86*height n/100)≤B.card ∧
          (∀ x∈A,∀ y∈B,∀ l∈C,∀ b,¬jumps f r x y i j l b) ∧
          Grid f r E A B ∧ Rules f r E W (height n/20000) ∧
          ∀ pivot∈pivots,∀ x∈A∪B,∀ y∈A∪B,∀ t : Arm n,
            |GuardLinkQuietDen.L f r m pivot t x-GuardLinkQuietDen.L f r m pivot t y| <
              GuardLinkQuietDen.den (F f m) pivot t

theorem build {n : ℕ} {pol : Rule n} (a : 2^128≤n) (h : StripPoolShieldWindow.Output pol) :
    Result pol := by
  obtain ⟨f,V,o,chosen,s,sz,k,i,_,g⟩ := h
  obtain ⟨E,e,c,m,Y,Y0,H⟩ := g 3 (by decide)
  have p : ∀ i∈E,real (F f i) := fun i v => peerReal (o.1 i (mem_range.mp (s (e v)))).1.1
  have q := fun i v j t => k i (e v) j (e t)
  have hidden : ∀ y∈Y, Hidden f y E := by
    intro y b
    obtain ⟨L,_,j0,_,p0⟩ := (H y b).2
    exact ForestHiddenBlock.restrictHidden p0 j0
  refine ⟨f,V,o,chosen,s,sz,k,E,e,c,p,Y,Y0,?_⟩
  intro Z z
  obtain ⟨Y1,Y2,_,_,U⟩ := StripPoolShieldJoint.finish a (by decide : 3≤32)
    p q (StripPoolShieldHistory.base o) (e.trans s) ⟨i,m⟩ hidden Y0 z
  obtain ⟨L,H0,K⟩ := ForestQuietBudget.budget a
  obtain ⟨W,W0,w,J,D,external⟩ := U 0 _ (87*height n/100) (Nat.zero_le _) L (by rw [c];exact H0)
  obtain ⟨r,G,R,C,b,F⟩ := GuardLinkQuietSelect.select a le_rfl c p q J
  let M := 2^(86*height n/100+8*(n+1))
  have mp : 0<M := Nat.two_pow_pos _
  refine ⟨W,r,C,W0.trans Y2,w,J,D,fun x t => (G x t).1,b,?_,?_⟩
  · intro x t j d l b' z' h'
    have v := ((G x t).1.1 j d)
    rcases h' with ⟨z0,z1⟩|⟨u,h0,h1⟩
    · exact external x t j d _ v.1 v.2.1 l b' z' z0 z1
    exact StripPoolShieldWindow.prior a o s k (e d) ((H x (Y2 (W0 t))).1 j d)
      v.1 v.2.1 h0 l b' z' h1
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

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ ∀ pol : Rule n,allowed pol → Result pol :=
  (StripPoolFork.forced bad).mono fun _ h => ⟨h.1,fun _ u => build h.1 (StripPoolShieldWindow.result h u)⟩
#print axioms build
#print axioms forced
end
end StripPoolShieldResult
