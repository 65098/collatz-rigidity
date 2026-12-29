-- Lean 4.30.0-rc2. The hub is itself a quiet partner in every packed rectangle.
import StripPoolWitnessMass
namespace StripPoolMulti
open ForestGateFamily (height)
open ForestPoolPairs IslandPortRatioPoolWord IslandPortRatioPalette
open StripPoolSample StripPoolPolicy StripPoolBlind StripPoolLedger StripPoolBatches StripPoolReturn
open StripPoolRank StripPoolBand StripPoolMixed StripPoolOnline StripPoolTerminal StripPoolHubGrid
open IslandPortRatioOrdered StripPoolMap Finset Classical GateTest Filter
open GuardLinkPoolPhase GuardLinkJumpBox ForestJumpMixed
open ForestHiddenPrefix ForestJointSafe GuardLinkJumpExtreme GuardDualSlope 
open StripPoolPast StripPoolQuiet StripPoolPeel
open StripPoolPin
open StripPoolWitness
noncomputable section
variable {n a i j y : ℕ} {f : ℕ → Sample n} {U V W E : Finset ℕ} {r : ℕ → MapRow}
def unionAt (D : ℕ → Book) (T : Finset ℕ) (j : ℕ) := T.biUnion fun i => cover (D i j)
theorem fan (a : 2^128≤n) (o : Ordered (count n) (fun _ => True) f)
    (c : Chose (popular n) f (count n)) (u : V⊆range (count n))
    (k : ∀ i∈V,∀ j∈V,key (F f i)=key (F f j)) (g : ∀ i∈V,good f i)
    (p : 2^(46*height n/1000)<V.card)
    {D : ℕ → Book} (w : ∀ i,ValidBook f i (D i)) :
    ∃ j<count n,∃ T⊆V, groups n<T.card ∧ total n<(unionAt D T j).card ∧
      ∀ i∈T,j < i ∧ key (F f j)=key (F f i) ∧ each n<(cover (D i j)).card := by
  obtain ⟨_,r,e⟩ := StripPoolBatches.rates a p
  obtain ⟨j,l,z0⟩ := StripPoolWitnessMass.totalMass a o c u g p w
  let T := V.filter fun i => each n<(cover (D i j)).card
  have t : T⊆V := filter_subset ..
  have weak : ∑ i∈V \ T,(cover (D i j)).card ≤ total n := by
    apply (sum_le_card_nsmul _ _ (each n) ?_).trans
    · rw [smul_eq_mul]
      exact (Nat.mul_le_mul_right _
        ((card_le_card (sdiff_subset.trans u)).trans (card_range _).le)).trans r
    intro i v
    obtain ⟨q,f0⟩ := mem_sdiff.mp v
    exact le_of_not_gt fun h => f0 (mem_filter.mpr ⟨q,h⟩)
  have big : total n<∑ i∈T,(cover (D i j)).card := by
    rw [← sum_sdiff t] at z0
    omega
  have small : ∑ i∈T,(cover (D i j)).card ≤ T.card*num n := by
    rw [←smul_eq_mul,←sum_const]
    exact sum_le_sum fun i v =>
      (card_le_card (StripPoolWitnessMass.subset (w i) j)).trans ((card_filter_le ..).trans (volume a o c (mem_range.mp (u (t v)))).2.le)
  have eq : (unionAt D T j).card=∑ i∈T,(cover (D i j)).card := by
    apply card_biUnion
    intro i x l y n0
    have z (k0) : cover (D k0 j)⊆finalWords f k0 :=
      (StripPoolWitnessMass.subset (w k0) j).trans (filter_subset ..)
    rcases lt_or_gt_of_ne n0 with d|d
    · exact (terminal a o (mem_range.mp (u (t y))) d (k i (t x) l (t y))).mono (z i)
        ((z l).trans (volume a o c (mem_range.mp (u (t y)))).1)
    exact ((terminal a o (mem_range.mp (u (t x))) d (k l (t y) i (t x))).mono (z l)
      ((z i).trans (volume a o c (mem_range.mp (u (t x)))).1)).symm
  refine ⟨j,mem_range.mp l,T,t,Nat.lt_of_mul_lt_mul_right (e.trans_lt (big.trans_le small)),
    by rw [eq];exact big,?_⟩
  intro i v
  have z : each n<(cover (D i j)).card := (mem_filter.mp v).2
  obtain ⟨y,y0⟩ := card_pos.mp ((Nat.zero_le _).trans_lt z)
  obtain ⟨q,d,_⟩ := mem_filter.mp (mem_filter.mp (StripPoolWitnessMass.subset (w i) j y0)).2
  exact ⟨mem_range.mp q,d,z⟩


def Multi (n : ℕ) :=
  ∃ (f : ℕ → Sample n) (D : ℕ → Book) (j : ℕ) (T : Finset ℕ),
    Ordered (count n) (fun _ => True) f ∧ Chose (popular n) f (count n) ∧
    (∀ i,ValidBook f i (D i)) ∧ j<count n ∧ T⊆range (count n) ∧
    groups n<T.card ∧ total n<(unionAt D T j).card ∧
    ∀ i∈T,j < i ∧ key (F f j)=key (F f i) ∧ good f i ∧ each n<(cover (D i j)).card
theorem result (a0 : 2^128≤n) (p : StripPoolPriority.Joint n) : Multi n := by
  obtain ⟨f,V,o,c,u,b,k,g,_⟩ := p
  choose D w using fun i => StripPoolWitness.build f i
  obtain ⟨j,j0,T,t,z,y,x⟩ := StripPoolMulti.fan a0 o c u k g b w
  exact ⟨f,D,j,T,o,c,w,j0,t.trans u,z,y,fun i v =>
    ⟨(x i v).1,(x i v).2.1,g i (t v),(x i v).2.2⟩⟩

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, 2^128≤n ∧ Multi n :=
  (StripPoolPriority.forced bad).mono fun _ h => ⟨h.1,result h.1 h.2⟩
#print axioms StripPoolMulti.fan
#print axioms result
#print axioms forced
end
end StripPoolMulti
