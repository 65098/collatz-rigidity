-- Lean 4.30.0-rc2. One large early table, one column set, many later batches.
import StripPoolMap
namespace StripPoolHubGrid
open ForestGateFamily ForestPoolPairs IslandPortRatioPoolWord IslandPortRatioPalette IslandPortRatioRelay
open StripPoolSample StripPoolPolicy StripPoolBlind StripPoolLedger StripPoolBatches StripPoolReturn
open StripPoolRank StripPoolBand StripPoolMixed StripPoolOnline StripPoolTerminal
open IslandPortRatioOrdered StripPoolMap Finset Classical GateTest Filter
noncomputable section
variable {n j : ℕ} {f : ℕ → Sample n} {T W : Finset ℕ}
def howMany (n : ℕ) := 2^(7*height n/1000)
def per (n : ℕ) := 2^(891*height n/1000)
def part (r : ℕ → MapRow) (W : Finset ℕ) (i : ℕ) := W.filter fun y => (r y).batch=i
def GoodGrid (n : ℕ) :=
  ∃ (f : ℕ → Sample n) (j : ℕ) (T W : Finset ℕ) (r : ℕ → MapRow) (C : Finset (Col n)),
    Ordered (count n) (fun _ => True) f ∧ Chose (popular n) f (count n) ∧
    j<count n ∧ T⊆range (count n) ∧ W⊆fromRow f T j ∧
    bulk n<W.card ∧ howMany n<T.card ∧ n/2^100<C.card ∧ Grid (F f j) C ∧
    (∀ i∈T,j < i ∧ key (F f j)=key (F f i) ∧ good f i ∧ per n<(part r W i).card) ∧
    (∀ y∈W,DataAt f j T y (r y)) ∧
    ∀ x∈W,∀ y∈W,StripPoolMap.Pairwise f j (r x) (r y)

theorem packing (o : Ordered (count n) (fun _ => True) f)
    (a : 2^128≤n) (c : Chose (popular n) f (count n)) (s : T⊆range (count n))
    (b : 2*bulk n<W.card) {r : ℕ → MapRow} (w : ∀ y∈W,DataAt f j T y (r y)) :
    ∃ H⊆T,∃ Y⊆W,bulk n<Y.card ∧ howMany n<H.card ∧
    (∀ i∈H,per n<(part r Y i).card) ∧ ∀ y∈Y,(r y).batch∈H := by
  let H := T.filter fun i => per n<(part r W i).card
  let Y := W.filter fun y => (r y).batch∈H
  have t : H⊆T := filter_subset ..
  have l : Y⊆W := filter_subset ..
  have z : W \ Y⊆(T \ H).biUnion (part r W) := by
    intro x v
    obtain ⟨u,p⟩ := mem_sdiff.mp v
    exact mem_biUnion.mpr ⟨(r x).batch,mem_sdiff.mpr ⟨(w x u).1,fun h =>
      p (mem_filter.mpr ⟨u,h⟩)⟩,mem_filter.mpr ⟨u,rfl⟩⟩
  have small : (W \ Y).card≤bulk n := by
    apply (card_le_card z).trans
    apply card_biUnion_le.trans
    apply (sum_le_card_nsmul _ _ (per n) (fun i u => le_of_not_gt fun v =>
      (mem_sdiff.mp u).2 (mem_filter.mpr ⟨(mem_sdiff.mp u).1,v⟩))).trans
    rw [smul_eq_mul]
    apply (Nat.mul_le_mul_right _ ((card_le_card (sdiff_subset.trans s)).trans (card_range _).le)).trans
    unfold count per bulk;rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have q : bulk n<Y.card := by have := card_le_card_sdiff_add_card (s:=W) (t:=Y);omega
  have lim : Y.card≤H.card*num n := by
    have m : Y⊆H.biUnion (finalWords f) := fun y v => mem_biUnion.mpr
      ⟨_,(mem_filter.mp v).2,(mem_filter.mp (w y (l v)).2.1).1⟩
    apply (card_le_card m).trans
    apply card_biUnion_le.trans
    rw [←smul_eq_mul,←sum_const]
    exact sum_le_sum fun i u => (volume a o c (mem_range.mp (s (t u)))).2.le
  have v : howMany n*num n≤bulk n := by
    unfold howMany num bulk;rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨H,t,Y,l,q,Nat.lt_of_mul_lt_mul_right (v.trans_lt (q.trans_le lim)),?_,
    fun y u => (mem_filter.mp u).2⟩
  intro i u
  apply lt_of_lt_of_le (mem_filter.mp u).2
  apply card_le_card
  intro y v
  obtain ⟨p,g⟩ := mem_filter.mp v
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨p,by rwa [g]⟩,g⟩

theorem result (a : 2^128≤n) (h : Hub n) : GoodGrid n := by
  obtain ⟨f,V,o,c,s,_,_,g,_,_,j,p,T,l,_,b,m,_⟩ := h
  obtain ⟨C,u,r0⟩ := StripPoolMixed.uniform a (peerReal (o.1 j p).1.1)
  obtain ⟨W,_,q,r,e,d⟩ := StripPoolMap.select a o p (l.trans s) (fun i v => (m i v).2.1) b
  obtain ⟨H,t,Y,v,y,r1,x,k⟩ := packing o a c (l.trans s) q e
  refine ⟨f,j,H,Y,r,C,o,c,p,t.trans (l.trans s),?_,y,r1,u,r0,?_,?_,
    fun i b w z => d i (v b) w (v z)⟩
  · intro z b
    exact mem_biUnion.mpr ⟨_,k z b,(e z (v b)).2.1⟩
  · intro i b
    exact ⟨(m i (t b)).1,(m i (t b)).2.1,g i (l (t b)),x i b⟩
  exact fun z b => ⟨k z b,(e z (v b)).2⟩
theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, 2^128≤n ∧ GoodGrid n :=
  (StripPoolReturn.forced bad).mono fun _ h => ⟨h.1,result h.1 h.2⟩
#print axioms packing
#print axioms result
#print axioms forced
end
end StripPoolHubGrid
