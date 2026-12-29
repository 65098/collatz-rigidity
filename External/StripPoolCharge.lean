-- Lean 4.30.0-rc2. A list is shared by every row of a block. Clocks now cost only B/2000 bits each.
import StripPreEdge
namespace StripPoolCharge
open StripPreSpan ForestGateFamily ForestGateUniversal CrossScale Clock24
open Finset Classical
open StripPreCharge (bucket)
noncomputable section
variable {n h x y z d j s r : ℕ}
def speed (n : ℕ) := height n/2000
def room (n : ℕ) := 2^(99*height n/100)
def mark (U : Finset ℕ) (n h r : ℕ) := (Ico (2^h) (2^(h+1))).filter fun x =>
  ∃ z∈U, ∃ d j, d≤2^speed n ∧ Visit n d j z (x+r)
theorem time (a : 2^128≤n) (p : InBlock h n) : 6*h+1≤2^speed n := by
  have w : 6*(n+2)+3≤speed n := by
    rw [speed,Nat.le_div_iff_mul_le (by decide : 0<2000),height,Nat.le_div_iff_mul_le (by decide : 0<10)]
    have l : 1000000≤n := by omega
    clear a p
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l;ring_nf;omega
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0<2) w)
  have e := Nat.pow_le_pow_left (Nat.lt_two_pow_self : n+2<2^(n+2)).le 6
  rw [pow_add,pow_mul'];have := p.2;have := Nat.two_pow_pos (n+2);have := Nat.pow_pos this (n:=6);omega
theorem count (a : 2^128≤n) (p : InBlock h n) (v : r≤1) (t : z∈StripNearTest.shell n)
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
    have t0 := (mem_Ioc.mp t).1
    exact mem_Ico.mpr ⟨min'_le _ _ w,StripPreSpan.close a p t0.le (by omega) b e (c.trans o.symm)⟩
  simpa only [Nat.card_Ico,Nat.add_sub_cancel_left] using card_le_card f

theorem shift (a : 2^128≤n) (p : InBlock h n) (l : x≤2^(h+1))
    (t : z∈StripNearTest.shell n) (q : d≤2^speed n ∧ Visit n d j z x) : j < 2^(speed n+2) := by
  obtain ⟨b,_,_,c⟩ := size a p
  have f := (mem_Ioc.mp t).1
  have u : tol n≤2^(height n-1) := Nat.pow_le_pow_right (by decide) (by unfold g;omega)
  have o := q.2.2.2.1
  have v : 2^j≤run x d := by
    apply le_trans _ (Nat.mul_div_le (run x d) (2^j))
    exact Nat.le_mul_of_pos_right _ (by omega)
  have r := v.trans ((MobileTail.rise x d).trans (Nat.mul_le_mul_left _ l))
  rw [← pow_add] at r
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp r
  rw [pow_add];have := q.1;have := time a p;omega

theorem bound {V0 : Finset ℕ} (t0 : V0⊆StripNearTest.shell n) (a : 2^128≤n) (p : InBlock h n) (v : r≤1) :
    (mark V0 n h r).card ≤ (V0).card*2^(3*speed n+4)*width n h := by
  let V := range (2^speed n+1)
  let U := range (2^(speed n+2))
  let I := V0 ×ˢ (V ×ˢ (U ×ˢ V))
  let C := fun w : ℕ × ℕ × ℕ × ℕ => bucket n h r w.1 w.2.1 w.2.2.1 w.2.2.2
  have b : mark V0 n h r⊆I.biUnion C := by
    intro x w
    obtain ⟨u,z,t,d,j,q⟩ := mem_filter.mp w
    have l := (mem_Ico.mp u).2
    have h0 := shift a p (by omega : x+r≤2^(h+1)) (t0 t) q
    refine mem_biUnion.mpr ⟨(z,d,j,odds (x+r) d),mem_product.mpr ⟨t,mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le q.1),mem_product.mpr ⟨mem_range.mpr h0,?_⟩⟩⟩,
      mem_filter.mpr ⟨u,q.2,rfl⟩⟩
    exact mem_range.mpr (Nat.lt_succ_of_le ((ForestGateFiber.oddCount _ _).trans q.1))
  have y := (card_le_card b).trans (card_biUnion_le.trans (sum_le_card_nsmul _ _ (width n h)
    (fun w t => count a p v (t0 (mem_product.mp t).1) _ _ _)))
  rw [smul_eq_mul] at y
  apply y.trans
  apply Nat.mul_le_mul_right
  simp only [I,U,V,card_product,card_range]
  apply Nat.mul_le_mul_left
  have q : 2^speed n+1≤2^(speed n+1) := by rw [pow_succ];have := Nat.two_pow_pos (speed n);omega
  apply (Nat.mul_le_mul q (Nat.mul_le_mul_left _ q)).trans
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)


def charged (U : Finset ℕ) (n h : ℕ) := mark U n h 0 ∪ mark U n h 1
def gain (h : ℕ) := h/10000
theorem small {U : Finset ℕ} (t : U⊆StripNearTest.shell n)
    (m : U.card≤room n) (a : 2^128≤n) (p : InBlock h n) :
    (charged U n h).card * 2^gain h ≤ 2^h := by
  have u := size a p
  have b := (card_union_le (mark U n h 0) (mark U n h 1)).trans
    (Nat.add_le_add (bound t a p (by decide : 0≤1)) (bound t a p (le_refl 1)))
  apply (Nat.mul_le_mul_right _ b).trans
  rw [← two_mul]
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ m)))).trans
  rw [width,room,← pow_add,← pow_add,← pow_succ',← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold g speed gain;omega)
#print axioms time
#print axioms bound
#print axioms small
end
end StripPoolCharge
