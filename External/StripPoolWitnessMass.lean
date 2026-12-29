-- Lean 4.30.0-rc2. Count a word once per real quiet partner, irrespective of its rectangles.
import StripPoolWitness
namespace StripPoolWitnessMass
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
variable {S : Book}
theorem subset (w : ValidBook f i S) (j : ℕ) :
    cover (S j)⊆debit f i j := by
  intro y Y
  obtain ⟨t,u,v⟩ := mem_biUnion.mp Y
  obtain ⟨P,m⟩ := (w j).1.1 t u
  obtain ⟨_,_,_,a,E,b,J,r,h,C,q,_⟩ := P
  have g := ((q y v).2.2.2.2.2 j J).1
  exact mem_filter.mpr ⟨m v,mem_filter.mpr ⟨mem_range.mpr (b.2.2 j J).1,
    (b.2.2 j J).2,mem_image.mpr ⟨_,g.1,g.2.1⟩⟩⟩

theorem countEq (w : ValidBook f i S) :
    (∑ y∈finalWords f i,(partners n S y).card) =
    ∑ j∈range (count n),(cover (S j)).card := by
  simp_rw [partners,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  have eq : ((finalWords f i).filter fun y => y∈cover (S j))=cover (S j) := by
    ext y
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr
      ⟨(mem_filter.mp (subset w j h)).1,h⟩⟩
  rw [←card_filter,eq]

theorem lower (a0 : 2^128≤n) (o : Ordered (count n) (fun _ => True) f)
    (c : Chose (popular n) f (count n)) (q : i<count n) (g : good f i) (w : ValidBook f i S) :
    num n*demand n≤6*(∑ j∈range (count n),(cover (S j)).card) := by
  let X := (finalWords f i).filter fun y => ¬(partners n S y).card<demand n/2
  have b := uncommon a0 o q g w
  have d := card_filter_add_card_filter_not (s:=finalWords f i)
    (p:=fun y => (partners n S y).card<demand n/2)
  rw [(volume a0 o c q).2] at d
  have t : residue n*2≤num n := by
    have := (StripPoolRates.room a0).1
    unfold residue num
    rw [←pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have s : num n≤2*X.card := by unfold X;omega
  have u : demand n≤3*(demand n/2) := by have := (StripPoolPast.rates a0).1;omega
  rw [←countEq w]
  calc
    _ ≤ 2*X.card*(3*(demand n/2)) := Nat.mul_le_mul s u
    _ = 6*(X.card*(demand n/2)) := by ring
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      rw [←smul_eq_mul,←sum_const]
      apply le_trans _ (sum_le_sum_of_subset (show X⊆finalWords f i from filter_subset ..))
      exact sum_le_sum fun _ h => not_lt.mp (mem_filter.mp h).2

theorem totalMass (a0 : 2^128≤n) (o : Ordered (count n) (fun _ => True) f)
    (c : Chose (popular n) f (count n)) (s : V⊆range (count n))
    (g : ∀ i∈V,good f i) (l : 2^(46*height n/1000)<V.card)
    {D : ℕ → Book} (w : ∀ i,ValidBook f i (D i)) :
    ∃ j∈range (count n),2*total n<∑ i∈V,(cover (D i j)).card := by
  have t : 6*(count n*(2*total n))<V.card*(num n*demand n) := by
    have := (StripPoolRates.room a0).1
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (show 6≤2^3 by decide))
    apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right l
      (show 0<num n*demand n by unfold num demand;positivity))
    unfold count total num demand
    rw [←pow_succ',←pow_add,←pow_add,←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  by_contra! v
  have b := sum_le_card_nsmul _ _ _ v
  rw [smul_eq_mul,card_range,sum_comm] at b
  apply t.not_ge
  apply le_trans _ (Nat.mul_le_mul_left 6 b)
  rw [mul_sum,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i u => lower a0 o c (mem_range.mp (s u)) (g i u) (w i)
#print axioms subset
#print axioms countEq
#print axioms lower
#print axioms totalMass
end
end StripPoolWitnessMass
