-- Lean 4.30.0-rc2. A quiet rectangle on words with a specified real terminal batch.
import StripPoolPastSafe
import ForestQuietReverse
namespace StripPoolQuiet
open ForestGateFamily ForestPoolPairs IslandPortRatioPoolWord IslandPortRatioPalette IslandPortRatioRelay
open StripPoolSample StripPoolPolicy StripPoolBlind StripPoolLedger StripPoolBatches StripPoolReturn
open StripPoolRank StripPoolBand StripPoolMixed StripPoolOnline StripPoolTerminal StripPoolHubGrid
open IslandPortRatioOrdered StripPoolMap Finset Classical GateTest Filter
open GuardLinkPoolPhase GuardLinkJumpBox ForestJumpMixed
open ForestHiddenPrefix ForestJointSafe GuardLinkJumpExtreme GuardDualSlope StripPoolAfter
noncomputable section
variable {n a i y : ℕ} {f : ℕ → Sample n} {U V W E : Finset ℕ} {r : ℕ → MapRow}
open StripPoolPast StripPoolPastSafe
def Ticket (f : ℕ → Sample n) (a i : ℕ) (r : ℕ → MapRow) (E : Finset ℕ)
    (h : ℕ → ℕ → ℕ) (y : ℕ) :=
  (r y).batch=i ∧ h y a=(r y).first ∧ (r y).last∈stops f i ∧
  word (atRow (F f i) (r y).last)=y ∧ RowsAt f y E (h y) ∧
  ∀ j∈E,mark f j i y (h y j) ∧ ∀ l c,
    out (atRow (F f j) (h y j)) l c=out (atRow (F f i) (r y).last) l c ∧
    ∀ z∈other f i,Strong n z (out (atRow (F f j) (h y j)) l c)

def RectWith (L : ℕ → Finset ℕ) (f : ℕ → Sample n) (a i : ℕ) (r : ℕ → MapRow) (A B : Finset ℕ) :=
  Disjoint A B ∧ A.card=side n ∧ B.card=side n ∧
  ∃ E, Before f a i E ∧ ∃ (h : ℕ → ℕ → ℕ) (C : Finset (Col n)),
    (∀ y∈A∪B,∀ j∈E,j≠a → j∉L y) ∧
    (∀ y∈A∪B,Ticket f a i r E h y) ∧ n/2^100<C.card ∧
    ∃ s∈E,∃ t∈E,s≠t ∧ ∀ x∈A,∀ y∈B,∀ l∈C,∀ b,
      ¬jumps f h x y s t l b ∧ ¬jumps f h y x s t l b ∧ ∀ k : ℕ,∀ u v : ℕ,
        (GuardLinkJumpSafe.changeAt (F f s) (F f k) (h x s) (h y s) u v l b ↔
          GuardLinkJumpSafe.changeAt (F f t) (F f k) (h x t) (h y t) u v l b)

abbrev Rect (f : ℕ → Sample n) (a i : ℕ) (r : ℕ → MapRow) (A B : Finset ℕ) :=
  RectWith (fun _ => ∅) f a i r A B

theorem halves {S : Finset ℕ} (L : keep n<S.card) :
    ∃ X⊆S,∃ Y⊆S,Disjoint X Y ∧ X.Nonempty ∧ Y.Nonempty ∧
      2^(8*(n+1))*side n≤X.card ∧ 2^(8*(n+1))*side n≤Y.card := by
  have e : keep n = 2^(8*(n+1))*side n*2 := by
    rw [keep,side,←pow_add,←pow_succ,add_comm (8*(n+1))]
  have p : 0<2^(8*(n+1))*side n := by unfold side;positivity
  obtain ⟨X,x,c⟩ := le_card_iff_exists_subset_card.mp
    (show 2^(8*(n+1))*side n≤S.card by omega)
  have hs := card_sdiff_of_subset x
  exact ⟨X,x,S \ X,sdiff_subset,disjoint_sdiff_self_right,card_pos.mp (by omega),
    card_pos.mp (by omega),c.ge,by omega⟩

theorem rectAvoid (a0 : 2^128≤n) (o : Ordered (count n) (fun _ => True) f)
    (q : i<count n) (g : good f i)
    (d : ∀ y∈V,DataAt f a U y (r y)) (v : ∀ y∈V,(r y).batch=i)
    (l : leftOver n<V.card) (L0 : ℕ → Finset ℕ) (cut0 : ∀ y∈V,(L0 y).card<demand n/2) :
    ∃ A⊆V,∃ B⊆V,RectWith L0 f a i r A B := by
  have y0 (y) (u : y∈V) : y∈debit f i a := (v y u) ▸ (d y u).2.1
  obtain ⟨E,b,W,w,H,t,clear0⟩ := tablesAvoid a0 q g y0 l L0 cut0
  have e : E.Nonempty := ⟨a,b.1⟩
  have p (j) (J : j∈E) : real (F f j) := peerReal (o.1 j ((b.2.2 j J).1.trans q)).1.1
  have k (j) (J : j∈E) (u) (U : u∈E) : key (F f j)=key (F f u) :=
    (b.2.2 j J).2.trans (b.2.2 u U).2.symm
  obtain ⟨S,s,L,R⟩ := ForestJointSafe.select a0 p k e
    (fun y Y => historical a0 o q b (t y Y)) (StripPoolPast.rates a0).2.2.1 H
  obtain ⟨h,z,C,c,J⟩ := ForestQuietLarge.large a0 le_rfl e p k R
  let P : Fin 4 ↪ ℕ := (E.orderEmbOfFin b.2.1).toEmbedding
  have pe (j) : P j∈E := E.orderEmbOfFin_mem b.2.1 j
  obtain ⟨X,x,Y,y,xy,xp,yp,mx,my⟩ := halves L
  obtain ⟨u,m,ne,G,g0,D,d0,lg,ld,l0⟩ := J P pe X x Y y xp yp
  obtain ⟨A,ag,ac⟩ := le_card_iff_exists_subset_card.mp
    (Nat.le_of_mul_le_mul_left (mx.trans lg) (Nat.two_pow_pos _))
  obtain ⟨B,bd,bc⟩ := le_card_iff_exists_subset_card.mp
    (Nat.le_of_mul_le_mul_left (my.trans ld) (Nat.two_pow_pos _))
  have ax := ag.trans g0
  have by0 := bd.trans d0
  have av := ax.trans x
  have bv := by0.trans y
  refine ⟨A,av.trans (s.trans w),B,bv.trans (s.trans w),xy.mono ax by0,ac,bc,E,b,h,C,
    (fun y0 u0 => clear0 y0 (s (union_subset av bv u0))),?_,c,
    P u,pe u,P m,pe m,ne,?_⟩
  · intro t0 T
    have hS := union_subset av bv T
    have hx := w (s hS)
    have r0 := d t0 hx
    have v0 := v t0 hx
    have y1 := (z t0 hS).1
    obtain ⟨t1,w1,e1,j1⟩ := traceBack a0 o q b (t t0 (s hS)) y1
    have first := uniqueRow a0 (p a b.1) (y1.1 a b.1).1 r0.2.2.1.1
      ((y1.1 a b.1).2.1.trans r0.2.2.1.2.1.symm)
    have u1 := r0.2.2.2
    rw [v0] at u1
    have last := uniqueRow a0 (peerReal (o.1 i q).1.1) (mem_filter.mp w1).1
      (mem_filter.mp u1.1).1 (e1.trans u1.2.symm)
    refine ⟨v0,first,u1.1,u1.2,y1,?_⟩
    intro j j0
    refine ⟨(j1 j j0).1,fun l b0 => ⟨by rw [←last];exact (j1 j j0).2 l b0,?_⟩⟩
    intro u0 h0
    exact (z t0 hS).2 j j0 l b0 u0 (Or.inl ⟨h0,by
      obtain ⟨k0,hk0,hu0⟩ := mem_biUnion.mp h0
      exact StripPoolSample.inside a0 (o.1 k0 (mem_range.mp (mem_erase.mp hk0).2)).1 hu0⟩)
  intro x X y Y l lC b
  have Q := l0 x (ag X) y (bd Y) l lC b
  refine ⟨Q,fun hj => Q ((ForestQuietReverse.reverse a0 p (pe u) (pe m)
    (z x (av X)).1 (z y (bv Y)).1 l b).mpr hj),?_⟩
  unfold jumps GuardLinkJumpSafe.changeAt at Q
  intro k u v
  unfold GuardLinkJumpSafe.changeAt
  rw [not_ne_iff.mp Q]
theorem rect (a0 : 2^128≤n) (o : Ordered (count n) (fun _ => True) f)
    (q : i<count n) (g : good f i)
    (d : ∀ y∈V,DataAt f a U y (r y)) (v : ∀ y∈V,(r y).batch=i)
    (l : leftOver n<V.card) : ∃ A⊆V,∃ B⊆V,Rect f a i r A B := by
  have k := (StripPoolPast.rates a0).1
  exact rectAvoid a0 o q g d v l (fun _ => ∅) (by simp;omega)
#print axioms halves
#print axioms rectAvoid
#print axioms rect
end
end StripPoolQuiet

