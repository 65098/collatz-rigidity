-- Lean 4.30.0-rc2. Count every source with any allowed clock and any binary scale.
import StripPreSpan
namespace StripPreCharge
open StripPreSpan ForestGateFamily ForestGateUniversal CrossScale Clock24
open Finset Classical
noncomputable section
variable {n h x y z d j s r : ℕ}

def Hit (n x : ℕ) := ∃ z∈StripFuzzyMass.targets n, ∃ d j, Visit n d j z x
def bucket (n h r z d j s : ℕ) := (Ico (2^h) (2^(h+1))).filter fun x =>
  Visit n d j z (x+r) ∧ odds (x+r) d=s
def marked (n h r : ℕ) := (Ico (2^h) (2^(h+1))).filter fun x => Hit n (x+r)
theorem count (a : 2^128≤n) (p : InBlock h n) (v : r≤1) (t : z∈StripFuzzyMass.targets n)
    (d j s : ℕ) : (bucket n h r z d j s).card≤width n h := by
  let A := bucket n h r z d j s
  rcases A.eq_empty_or_nonempty with g|g
  · rw [show bucket n h r z d j s=∅ from g];simp
  let i := A.min' g
  have u : i∈A := min'_mem _ g
  obtain ⟨l,b,c⟩ := mem_filter.mp u
  have m := (mem_Ico.mp l).2
  have f : A⊆Ico i (i+width n h) := by
    intro k w
    obtain ⟨_,e,o⟩ := mem_filter.mp w
    have t0 := (mem_Ioc.mp (mem_filter.mp t).1).1
    exact mem_Ico.mpr ⟨min'_le _ _ w,StripPreSpan.close a p t0.le (by omega) b e (c.trans o.symm)⟩
  simpa only [Nat.card_Ico,Nat.add_sub_cancel_left] using card_le_card f

theorem shift (a : 2^128≤n) (p : InBlock h n) (l : x≤2^(h+1))
    (t : z∈StripFuzzyMass.targets n) (q : Visit n d j z x) : j < 2^(g n+2) := by
  obtain ⟨b,_,_,c⟩ := size a p
  have f := (mem_Ioc.mp (mem_filter.mp t).1).1
  have u : tol n≤2^(height n-1) := Nat.pow_le_pow_right (by decide) (by unfold g;omega)
  have o := q.2.2.1
  have v : 2^j≤run x d := by
    apply le_trans _ (Nat.mul_div_le (run x d) (2^j))
    exact Nat.le_mul_of_pos_right _ (by omega)
  have r := v.trans ((MobileTail.rise x d).trans (Nat.mul_le_mul_left _ l))
  rw [← pow_add] at r
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp r
  rw [pow_add];have := q.1;omega

theorem bound (a : 2^128≤n) (p : InBlock h n) (v : r≤1) :
    (marked n h r).card ≤ (StripFuzzyMass.targets n).card*2^(3*g n+4)*width n h := by
  let V := range (2^g n+1)
  let U := range (2^(g n+2))
  let I := StripFuzzyMass.targets n ×ˢ (V ×ˢ (U ×ˢ V))
  let C := fun w : ℕ × ℕ × ℕ × ℕ => bucket n h r w.1 w.2.1 w.2.2.1 w.2.2.2
  have b : marked n h r⊆I.biUnion C := by
    intro x w
    obtain ⟨u,z,t,d,j,q⟩ := mem_filter.mp w
    have l := (mem_Ico.mp u).2
    have h0 := shift a p (by omega : x+r≤2^(h+1)) t q
    refine mem_biUnion.mpr ⟨(z,d,j,odds (x+r) d),mem_product.mpr ⟨t,mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le q.1),mem_product.mpr ⟨mem_range.mpr h0,?_⟩⟩⟩,
      mem_filter.mpr ⟨u,q,rfl⟩⟩
    exact mem_range.mpr (Nat.lt_succ_of_le ((ForestGateFiber.oddCount _ _).trans q.1))
  have y := (card_le_card b).trans (card_biUnion_le.trans (sum_le_card_nsmul _ _ (width n h)
    (fun w t => count a p v (mem_product.mp t).1 _ _ _)))
  rw [smul_eq_mul] at y
  apply y.trans
  apply Nat.mul_le_mul_right
  simp only [I,U,V,card_product,card_range]
  apply Nat.mul_le_mul_left
  have q : 2^g n+1≤2^(g n+1) := by rw [pow_succ];have := Nat.two_pow_pos (g n);omega
  apply (Nat.mul_le_mul q (Nat.mul_le_mul_left _ q)).trans
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def charged (n h : ℕ) := marked n h 0 ∪ marked n h 1
def gain (h : ℕ) := h/4000
theorem small (a : 2^128≤n) (p : InBlock h n) :
    (charged n h).card * 2^gain h ≤ 2^h := by
  have m := StripFuzzyCount.bound (S:=StripFuzzyMass.targets n) a (fun i u => (mem_filter.mp u).2)
  have w := (StripLoosePrice.slack a).2.2
  unfold StripLoosePrice.budget at w
  have u := size a p
  have b := (card_union_le (marked n h 0) (marked n h 1)).trans
    (Nat.add_le_add (bound a p (by decide : 0≤1)) (bound a p (le_refl 1)))
  apply (Nat.mul_le_mul_right _ b).trans
  rw [← two_mul]
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ m)))).trans
  rw [width,← pow_add,← pow_add,← pow_succ',← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold g gain;omega)
#print axioms count
#print axioms bound
#print axioms small
end
end StripPreCharge
