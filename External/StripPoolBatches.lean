-- Lean 4.30.0-rc2. Many large terminal batches charged to one earlier table.
import StripPoolLedger
namespace StripPoolBatches
open ForestGateFamily GuardLinkFan Finset Classical GateTest Filter
open StripPoolSample StripPoolPolicy StripPoolBlind StripPoolOnline StripPoolWindow StripPoolRank
open IslandPortRatioPoolWord IslandPortRatioPalette IslandPortRatioOrdered ForestPoolPairs
open StripPoolTerminal StripPoolThreshold StripPoolLedger
noncomputable section
variable {n i j y : ℕ} {f : ℕ → Sample n} {V : Finset ℕ}
def total (n : ℕ) := 2^(945*height n/1000)
def groups (n : ℕ) := 2^(8*height n/1000)
def each (n : ℕ) := 2^(893*height n/1000)
def large (f : ℕ → Sample n) (V : Finset ℕ) (j : ℕ) :=
  V.filter fun i => each n<(debit f i j).card

theorem rates (a : 2^128≤n) (p : 2^(46*height n/1000)<V.card) :
    count n*(2*total n) < V.card*(num n*demand n) ∧
    count n*each n≤total n ∧ groups n*num n≤total n := by
  have b := (StripPoolRates.room a).1
  unfold count total num demand groups each
  refine ⟨?_,?_,?_⟩
  · apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_right p (by positivity))
    rw [←pow_succ',←pow_add,←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [←pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [←pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)

theorem fan (a : 2^128≤n) (o : Ordered (count n) (fun _ => True) f)
    (c : Chose (popular n) f (count n)) (u : V⊆range (count n))
    (k : ∀ i∈V,∀ j∈V,key (F f i)=key (F f j)) (g : ∀ i∈V,good f i)
    (p : 2^(46*height n/1000)<V.card) :
    ∃ j<count n,∃ T⊆V, groups n<T.card ∧ total n<(fromRow f T j).card ∧
      ∀ i∈T,j < i ∧ key (F f j)=key (F f i) ∧ each n<(debit f i j).card := by
  obtain ⟨b,r,e⟩ := rates a p
  have m := b.trans_le (StripPoolLedger.floor a o c u g)
  rw [swap f V u] at m
  have h : ∃ j∈range (count n),2*total n<∑ i∈V,(debit f i j).card := by
    by_contra! d
    have q := sum_le_card_nsmul _ _ _ d
    rw [smul_eq_mul,card_range] at q
    exact m.not_ge q
  obtain ⟨j,l,w⟩ := h
  let T := large f V j
  have t : T⊆V := filter_subset ..
  have weak : ∑ i∈V \ T,(debit f i j).card ≤ total n := by
    apply (sum_le_card_nsmul _ _ (each n) ?_).trans
    · rw [smul_eq_mul]
      exact (Nat.mul_le_mul_right _
        ((card_le_card (sdiff_subset.trans u)).trans (card_range _).le)).trans r
    intro i v
    obtain ⟨q,f0⟩ := mem_sdiff.mp v
    exact le_of_not_gt fun h => f0 (mem_filter.mpr ⟨q,h⟩)
  have big : total n<∑ i∈T,(debit f i j).card := by
    rw [← sum_sdiff t] at w
    omega
  have small : ∑ i∈T,(debit f i j).card ≤ T.card*num n := by
    rw [←smul_eq_mul,←sum_const]
    exact sum_le_sum fun i v =>
      (card_filter_le ..).trans (volume a o c (mem_range.mp (u (t v)))).2.le
  have eq := once a o c (t.trans u) (fun i p j q => k i (t p) j (t q)) j
  refine ⟨j,mem_range.mp l,T,t,Nat.lt_of_mul_lt_mul_right (e.trans_lt (big.trans_le small)),
    by rw [eq.1];exact big,?_⟩
  intro i v
  have z : each n<(debit f i j).card := (mem_filter.mp v).2
  obtain ⟨y,y0⟩ := card_pos.mp ((Nat.zero_le _).trans_lt z)
  obtain ⟨q,d,_⟩ := mem_filter.mp (mem_filter.mp y0).2
  exact ⟨mem_range.mp q,d,z⟩

#print axioms rates
#print axioms fan
end
end StripPoolBatches
