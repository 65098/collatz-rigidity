-- Lean 4.30.0-rc2. Disjoint terminal words, not disjoint past occurrences. Exact double counting.
import StripPoolDelay
namespace StripPoolLedger
open ForestGateFamily GuardLinkFan Finset Classical GateTest Filter
open StripPoolSample StripPoolPolicy StripPoolBlind StripPoolOnline StripPoolWindow StripPoolRank
open IslandPortRatioPoolWord IslandPortRatioPalette IslandPortRatioOrdered ForestPoolPairs
open StripPoolTerminal StripPoolThreshold
noncomputable section
variable {n i j y : ℕ} {f : ℕ → Sample n} {V : Finset ℕ}
def debit (f : ℕ → Sample n) (i j : ℕ) :=
  (finalWords f i).filter fun y => j∈seen f i y
def bills (f : ℕ → Sample n) (V : Finset ℕ) :=
  ∑ i∈V,∑ y∈finalWords f i,(seen f i y).card
def fromRow (f : ℕ → Sample n) (V : Finset ℕ) (j : ℕ) :=
  V.biUnion fun i => debit f i j

theorem swap (f : ℕ → Sample n) (V : Finset ℕ) (u : V⊆range (count n)) :
    bills f V = ∑ j∈range (count n),∑ i∈V,(debit f i j).card := by
  rw [sum_comm];unfold bills
  apply sum_congr rfl
  intro i t
  have e (y : ℕ) : seen f i y=(range (count n)).filter fun j => j∈seen f i y := by
    ext j
    exact ⟨fun h => mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp (mem_filter.mp h).1).trans
      (mem_range.mp (u t))),h⟩,fun h => (mem_filter.mp h).2⟩
  rw [sum_congr rfl (fun y _ => congrArg card (e y))]
  simp_rw [debit,card_filter]
  rw [sum_comm]

theorem once (a : 2^128≤n) (o : Ordered (count n) (fun _ => True) f)
    (c : Chose (popular n) f (count n)) (u : V⊆range (count n))
    (k : ∀ i∈V,∀ j∈V,key (F f i)=key (F f j)) (j : ℕ) :
    (fromRow f V j).card=∑ i∈V,(debit f i j).card ∧
    fromRow f V j⊆words (F f j) \ finalWords f j := by
  have d (i) (t : i∈V) (l) (p : l∈V) (e : i<l) : Disjoint (debit f i j) (debit f l j) :=
    (terminal a o (mem_range.mp (u p)) e (k i t l p)).mono
      (filter_subset ..) ((filter_subset ..).trans (volume a o c (mem_range.mp (u p))).1)
  constructor
  · apply card_biUnion
    intro i t l p e
    rcases lt_or_gt_of_ne e with w|w
    · exact d i t l p w
    exact (d l p i t w).symm
  intro y t
  obtain ⟨i,v,w⟩ := mem_biUnion.mp t
  obtain ⟨r,h⟩ := mem_filter.mp w
  obtain ⟨q,b,z⟩ := mem_filter.mp h
  exact mem_sdiff.mpr ⟨z,fun x => disjoint_left.mp
    (terminal a o (mem_range.mp (u v)) (mem_range.mp q) b)
    x ((volume a o c (mem_range.mp (u v))).1 r)⟩

theorem identity (a : 2^128≤n) (o : Ordered (count n) (fun _ => True) f)
    (c : Chose (popular n) f (count n)) (u : V⊆range (count n))
    (k : ∀ i∈V,∀ j∈V,key (F f i)=key (F f j)) :
    bills f V=∑ j∈range (count n),(fromRow f V j).card := by
  rw [swap f V u]
  exact sum_congr rfl fun j _ => (once a o c u k j).1.symm

theorem floor (a : 2^128≤n) (o : Ordered (count n) (fun _ => True) f)
    (c : Chose (popular n) f (count n)) (u : V⊆range (count n))
    (g : ∀ i∈V,good f i) : V.card*(num n*demand n)≤bills f V := by
  rw [←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro i t
  rw [←(volume a o c (mem_range.mp (u t))).2,←smul_eq_mul,←sum_const]
  exact sum_le_sum (g i t)
#print axioms swap
#print axioms once
#print axioms identity
#print axioms floor
end
end StripPoolLedger
