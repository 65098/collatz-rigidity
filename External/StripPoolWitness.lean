-- Lean 4.30.0-rc2. For each terminal word, allow a different set of forbidden past partners.
import StripPoolPin
namespace StripPoolWitness
open ForestGateFamily ForestPoolPairs IslandPortRatioPoolWord IslandPortRatioPalette IslandPortRatioRelay
open StripPoolSample StripPoolPolicy StripPoolBlind StripPoolLedger StripPoolBatches StripPoolReturn
open StripPoolRank StripPoolBand StripPoolMixed StripPoolOnline StripPoolTerminal StripPoolHubGrid
open IslandPortRatioOrdered StripPoolMap Finset Classical GateTest Filter
open GuardLinkPoolPhase GuardLinkJumpBox ForestJumpMixed
open ForestHiddenPrefix ForestJointSafe GuardLinkJumpExtreme GuardDualSlope 
open StripPoolPast StripPoolQuiet StripPoolPeel
open StripPoolPin
noncomputable section
variable {n a i j y : ℕ} {f : ℕ → Sample n} {U V W E : Finset ℕ} {r : ℕ → MapRow}
def residue (n : ℕ) := 2^(920*height n/1000)
theorem anchor (a0 : 2^128≤n) (q : i<count n) (g : good f i)
    (p : V⊆finalWords f i) (b : residue n<V.card) :
    ∃ a,∃ W⊆V,leftOver n<W.card ∧ ∀ y∈W,y∈debit f i a := by
  obtain ⟨l,w,_⟩ := StripPoolPast.rates a0
  have h (y) (Y : y∈V) : seen f i y⊆range (count n) ∧ demand n-demand n/2≤(seen f i y).card :=
    ⟨(filter_subset ..).trans (range_mono q.le),(Nat.sub_le _ _).trans (g y (p Y))⟩
  obtain ⟨E,_,e,W,x,u,r⟩ := ForestCommonMany.many V (range (count n)) (seen f i)
    (demand n-demand n/2) (bitsPaid n) 1 ((Nat.two_pow_pos _).trans b)
    (by omega) (by omega) (by rwa [card_range]) h
  have t : leftOver n*2^(1*(bitsPaid n+1)) ≤ residue n := by
    have := (StripPoolRates.room a0).1
    unfold leftOver bitsPaid residue
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨a,A⟩ := card_pos.mp (show 0<E.card by omega)
  exact ⟨a,W,x,Nat.lt_of_mul_lt_mul_right ((t.trans_lt b).trans_le u),
    fun y Y => mem_filter.mpr ⟨p (x Y),r y Y A⟩⟩

theorem fresh (a0 : 2^128≤n) (o : Ordered (count n) (fun _ => True) f)
    (q : i<count n) (g : good f i) (p : V⊆finalWords f i) (b : residue n<V.card)
    (L : ℕ → Finset ℕ) (c : ∀ y∈V,(L y).card<demand n/2) :
    ∃ j∈range (count n),∃ t, Pinned f i j t ∧ (span t).Nonempty ∧
      span t⊆V ∧ ∀ y∈span t,j∉L y := by
  obtain ⟨a,W,s,h,m⟩ := anchor a0 q g p b
  have pick (y) (u : y∈W) : ∃ r, DataAt f a {i} y r ∧ r.batch=i := by
    obtain ⟨x,X⟩ := StripPoolReturn.witness a0 o q (m y u)
    obtain ⟨z,w,e⟩ := mem_image.mp (p (s u))
    exact ⟨⟨i,x,z⟩,⟨mem_singleton_self _,m y u,X,w,e⟩,rfl⟩
  choose! r t u using pick
  obtain ⟨A,l,B,d,w⟩ := rectAvoid a0 o q g t u h L (fun _ z => c _ (s z))
  obtain ⟨j,J,P,U⟩ := pin q w
  have ne : A.Nonempty := card_pos.mp (by rw [w.2.1];exact Nat.two_pow_pos _)
  exact ⟨j,J,(A,B),P,ne.mono subset_union_left,(union_subset l d).trans s,U⟩

abbrev Book := ℕ → Finset Tile
def ValidBook (f : ℕ → Sample n) (i : ℕ) (S : Book) :=
  ∀ j, Fits (Pinned f i j) (finalWords f i) (S j) ∧
    ∀ t, Pinned f i j t → (span t).Nonempty → ¬span t⊆finalWords f i \ cover (S j)
def partners (n : ℕ) (S : Book) (y : ℕ) :=
  (range (count n)).filter fun j => y∈cover (S j)
theorem build (f : ℕ → Sample n) (i : ℕ) : ∃ S, ValidBook f i S := by
  choose S s using fun j => saturate (Pinned f i j) (finalWords f i)
  exact ⟨S,s⟩

theorem uncommon (a0 : 2^128≤n) (o : Ordered (count n) (fun _ => True) f)
    (q : i<count n) (g : good f i) {S} (w : ValidBook f i S) :
    ((finalWords f i).filter fun y => (partners n S y).card<demand n/2).card≤residue n := by
  by_contra! b
  obtain ⟨j,J,t,P,N,H,u⟩ := fresh a0 o q g (filter_subset ..) b (partners n S)
    (fun _ x => (mem_filter.mp x).2)
  apply (w j).2 t P N
  intro y Y
  exact mem_sdiff.mpr ⟨(mem_filter.mp (H Y)).1,fun h => u y Y (mem_filter.mpr ⟨J,h⟩)⟩
#print axioms anchor
#print axioms fresh
#print axioms build
#print axioms uncommon
end
end StripPoolWitness
