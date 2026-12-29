-- Lean 4.30.0-rc2. Prune EVERY clock/carry class. A surviving edge is
-- protected for all its witnesses. Splitting by the overlap costs nothing.
import StripGateFixed
namespace StripGateBuckets
open StripGateCore StripGateBridge StripGateAvoid StripGateFixed
open ForestGateFamily ForestGateUniversal Finset Classical
noncomputable section
def limit (n h k : ℕ) := degree n h k / (StripGateFixed.colors h).card
def colored (n h k : ℕ) (c : Color) : Edges :=
  (core n h k).filter (realPair n h k c)
def kernel (n h k : ℕ) (c : Color) :=
  Classical.choose (peel (limit n h k) (colored n h k c))
def bucket (n h k : ℕ) (c : Color) (i : ℕ) :=
  (kernel n h k c).filter fun p => topWord n h k c p.1=i
def drop (n h k : ℕ) :=
  (StripGateFixed.colors h).biUnion fun c => colored n h k c \ kernel n h k c

theorem spec (n h k c) : kernel n h k c ⊆ colored n h k c ∧
    stable (limit n h k) (kernel n h k c) ∧
    (colored n h k c \ kernel n h k c).card ≤ vertices (colored n h k c)*limit n h k :=
  Classical.choose_spec (peel (limit n h k) (colored n h k c))

theorem small : admissible drop := by
  intro n _ h _ k _ _
  let W := 2*(2^height n+1)
  have sz (c : Color) : vertices (colored n h k c) ≤ W := by
    have sub : colored n h k c⊆graph n h k := (filter_subset _ _).trans (dense n h k).1
    have l : (colored n h k c).image Prod.fst ⊆ StripGateCore.gate n := by
      intro x m
      obtain ⟨q,v,rfl⟩ := mem_image.mp m
      exact (mem_product.mp (mem_filter.mp (sub v)).1).1
    have r : (colored n h k c).image Prod.snd ⊆ StripGateCore.gate n := by
      intro x m
      obtain ⟨q,v,rfl⟩ := mem_image.mp m
      exact (mem_product.mp (mem_filter.mp (sub v)).1).2
    unfold W;rw [two_mul]
    simpa only [StripGateCore.gate,card_range] using Nat.add_le_add (card_le_card l) (card_le_card r)
  have z : (drop n h k).card ≤ W*degree n h k := by
    apply card_biUnion_le.trans
    apply (sum_le_card_nsmul _ _ (W*limit n h k) (fun c _ =>
      (spec n h k c).2.2.trans (Nat.mul_le_mul_right _ (sz c)))).trans
    rw [smul_eq_mul,mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  apply (Nat.mul_le_mul_right _ z).trans
  rw [mul_right_comm]
  exact Nat.mul_div_le _ _

theorem inside {n h k x z v c} (t : x∉loss drop h)
    (a : 5000≤n) (p : InBlock h n) (q : InBlock k n) (l : k<h)
    (e : bridge n h k x z v) (m : (z,v)∈core n h k)
    (b : c∈StripGateFixed.colors h) (u : realPair n h k c (z,v)) :
    (z,v)∈bucket n h k c (topWord n h k c z) := by
  refine mem_filter.mpr ⟨?_,rfl⟩
  by_contra r
  have j : ∃ i, 5000 ≤ i ∧ InBlock h i := ⟨n,a,p⟩
  apply t
  rw [loss,dif_pos j,ForestGateUniversal.unique j.choose_spec.2 p]
  have w : (z,v)∈drop n h k :=
    mem_biUnion.mpr ⟨c,b,mem_sdiff.mpr ⟨mem_filter.mpr ⟨m,u⟩,r⟩⟩
  exact mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨mem_range.mpr l,q⟩,
    mem_filter.mpr ⟨e.1,z,v,w,e⟩⟩

theorem word {n h k c i} (a : 5000≤n) (p : InBlock h n) (q : InBlock k n)
    (l : k<h) {e} (m : e∈bucket n h k c i) :
    e∈core n h k ∧ realPair n h k c e ∧ topWord n h k c e.1=i ∧ lowWord n h k c e.2=i := by
  obtain ⟨g,t⟩ := mem_filter.mp m
  obtain ⟨s,r⟩ := mem_filter.mp ((spec n h k c).1 g)
  exact ⟨s,r,t,(common a p q l r).symm.trans t⟩

theorem full {n h k} (a : 5000≤n) (p : InBlock h n) (q : InBlock k n) (l : k<h)
    (c : Color) (i) : stable (limit n h k) (bucket n h k c i) := by
  intro e t
  obtain ⟨v,r⟩ := mem_filter.mp t
  have z := (spec n h k c).2.1 e v
  constructor
  · apply z.1.trans_le
    apply card_le_card
    intro x m
    obtain ⟨d,b⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨d,(congrArg (topWord n h k c) b).trans r⟩,b⟩
  apply z.2.trans_le
  apply card_le_card
  intro x m
  obtain ⟨d,b⟩ := mem_filter.mp m
  have w := (mem_filter.mp ((spec n h k c).1 d)).2
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨d,(common a p q l w).trans
    ((congrArg (lowWord n h k c) b).trans (word a p q l t).2.2.2)⟩,b⟩

theorem lower : ∀ᶠ n in Filter.atTop, ∀ h, InBlock h n → ∀ k, n≤h-k →
    2^(h-k-n/2)≤limit n h k := by
  apply (StripGateFixed.cost.and StripGateDegree.lower).mono
  rintro n ⟨g,u⟩ h p k r
  have c : 0<(StripGateFixed.colors h).card := by
    simp only [StripGateFixed.colors,stamps,card_product,card_range];positivity
  apply (Nat.le_div_iff_mul_le c).mpr
  rw [mul_comm]
  exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (show 0<2 by decide))).trans
    ((g h p k r).trans (u h p k (by omega)))

#print axioms small
#print axioms inside
#print axioms word
#print axioms full
#print axioms lower
end
end StripGateBuckets
