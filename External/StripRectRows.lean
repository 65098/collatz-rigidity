-- Lean 4.30.0-rc2. The whole high block is fixed in a table.
-- This accounts for its cost as well as the per-row rectangle cost.
import StripRectThrough
namespace StripRectRows
open GuardDualTable GuardPackShape StripTriGraph StripGateBridge StripBucketJoint
open StripGateClock StripGatePixel StripTriNetwork StripRectThrough
open ForestGateFamily ForestGateUniversal ForestLateTable Finset Classical
noncomputable section
variable {n : ℕ} {S : Finset ℕ} {D : ℕ → Data n}

def free (n h : ℕ) := base n-(h+1-precision n)
theorem room {h} (a : 5000≤n) (p : InBlock h n) : h+1-precision n≤base n := by
  have l := Nat.pow_le_pow_left (show 100*(n+2)≤101*(n+1) by omega) 6
  rw [mul_pow,mul_pow] at l
  have s := (tune a p).1.1
  have y := p.2
  have c := IslandPortDigitAfter.wide (s.trans y)
  have g : gap ((n+2)^6)≤IslandPortDigitAfter.clock ((n+2)^6) :=
    (Nat.log2_lt (by omega : 6*(n+2)^6≠0)).mpr
      ((show 6*(n+2)^6≤7*(n+2)^6 by omega).trans_lt Nat.lt_log2_self)
  unfold precision height base
  omega

theorem head {F : Data n} (a : 5000≤n) (s : Ok F) (j) :
    hi F j / 2^free n (F.h j) = GuardDualStrip.hi F % 2^(F.h j+1-base n) := by
  have b := room a (s.2 j).1
  rw [hi,digit,Nat.div_div_eq_div_mul,← pow_add,free,Nat.add_sub_of_le b,
    GuardDualStrip.split s,GuardDualStrip.add,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (show GuardDualStrip.low F < 2^base n from Nat.mod_lt _ (Nat.two_pow_pos _)),
    zero_add]

theorem rows (a : 5000≤n) (g : Kept S D) {i} (u : i∈S) (j) :
    S.card≤2^free n ((D i).h j) := by
  let B := 2^free n ((D i).h j)
  have f (x) (t : x∈S) :
      hi (D x) j/B=GuardDualStrip.hi (D i)%2^((D i).h j+1-base n) := by
    have p := (g.1.1.1.1.2.1 i u x t j).1
    unfold B
    rw [p,(g.1.1.1.2 i u x t).1,head a (ok (source g t))]
  rw [← card_range (2^free n ((D i).h j))]
  apply card_le_card_of_injOn (fun x => hi (D x) j%B)
  · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))
  intro x r y s e
  apply ForestLateTable.inject a g j r s
  change hi (D x) j = hi (D y) j
  exact (Nat.mod_add_div _ B).symm.trans ((congrArg₂ Nat.add e
    (congrArg (B * ·) ((f x r).trans (f y s).symm))).trans (Nat.mod_add_div _ B))

theorem imageSize (a : 5000≤n) (F : Data n) {j r k} (l : F.h k<F.h r) :
    ((slice F j r k).image Prod.snd).card≤2^(F.h r-F.h k) :=
  (card_le_card (image_subset_image (filter_subset _ _))).trans
    (rightCount (h:=F.h j) a l _)

theorem capacity (a : 5000≤n) (g : live S D) {i} (u : i∈S)
    {j r k} (b : (D i).h k<(D i).h r) :
    (S.biUnion fun x => (slice (D x) j r k).image Prod.snd).card ≤
      2^(free n ((D i).h j)+((D i).h r-(D i).h k)) := by
  apply card_biUnion_le.trans
  apply (sum_le_card_nsmul _ _ (2^((D i).h r-(D i).h k)) (fun x t => ?_)).trans
  · rw [smul_eq_mul,pow_add];exact Nat.mul_le_mul_right _ (rows a g.1.1 u j)
  have w := g.1.1.1.1.1.1.2.1 i u x t
  rw [(w r).1,(w k).1] at b ⊢
  exact imageSize a _ b

theorem sumBoxes (a : 5000≤n) (g : ready S D) {L R : ℕ → Finset ℕ} {j r k}
    (p : ∀ i∈S, (D i).h k<(D i).h r ∧ (D i).h r<(D i).h j ∧ Box (D i) j r k (L i) (R i))
    {i} (u : i∈S) :
    S.card*2^((D i).h r-(D i).h k-n/4) ≤ (S.biUnion R).card ∧
    (S.biUnion R).card≤2^(free n ((D i).h j)+((D i).h r-(D i).h k)) ∧
    (S.biUnion fun x => L x ×ˢ R x).card=n.sqrt*(S.biUnion R).card := by
  have t (x) (v : x∈S) : R x ⊆ (slice (D x) j r k).image Prod.snd := by
    intro y m
    have b := (p x v).2.2
    have w : ((D x).z j,y) ∈ L x ×ˢ R x := mem_product.mpr ⟨b.1,m⟩
    exact mem_image.mpr ⟨_,StripRectThrough.subset _ _ _ _ (b.2.2.2.2 w),rfl⟩
  have d : Set.PairwiseDisjoint (S:Set ℕ) R :=
    fun x v y w ne => (ForestTriRight.disjoint a g.1 v w ne (p x v).1 (p x v).2.1).mono (t x v) (t y w)
  have z : Set.PairwiseDisjoint (S:Set ℕ) (fun x => L x ×ˢ R x) := by
    intro x v y w ne
    exact disjoint_left.mpr fun _ m f => disjoint_left.mp (d v w ne)
      (mem_product.mp m).2 (mem_product.mp f).2
  refine ⟨?_,?_,?_⟩
  · rw [card_biUnion d,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x v
    have e := g.1.1.1.1.1.1.1.2.1 i u x v
    rw [(e r).1,(e k).1]
    exact (p x v).2.2.2.2.2.1
  · apply le_trans _ (capacity (j:=j) a g.1 u (p i u).1)
    exact card_le_card (biUnion_mono fun x v => t x v)
  rw [card_biUnion z,card_biUnion d,mul_sum]
  apply sum_congr rfl
  intro x v
  rw [card_product,(p x v).2.2.2.2.1]

#print axioms head
#print axioms rows
#print axioms capacity
#print axioms sumBoxes
end
end StripRectRows
