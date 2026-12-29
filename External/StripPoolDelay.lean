-- Lean 4.30.0-rc2. All earlier lists and the next D-1 lists are free even before joint rounding.
import StripPoolPriority
import ForestJointSafe
namespace StripPoolDelay
open Finset Classical GateTest Filter ForestPoolPairs GuardDualSlope
open StripPoolSample StripPoolPolicy StripPoolBlind StripPoolOnline StripPoolWindow
open IslandPortRatioPoolWord IslandPortRatioPalette IslandPortRatioOrdered
open StripPoolFrequent StripPoolAfter StripPoolOverlap StripNearTest
noncomputable section
variable {n i j y : ℕ} {f : ℕ → Sample n} {V E : Finset ℕ}
def lists (f : ℕ → Sample n) (i : ℕ) := (range (i+later n)).biUnion fun k => lot (f k)
theorem future (p : y∈bank f V i) :
    ∃ k∈V, i+later n≤k ∧ y∈words (F f k) := by
  obtain ⟨_,u⟩ := mem_filter.mp p
  by_contra! r
  have b : StripPoolOverlap.next V (fun x => words (F f x)) i y ⊆ Ioo i (i+later n) := by
    intro k x
    obtain ⟨t,v,z⟩ := mem_filter.mp x
    exact mem_Ioo.mpr ⟨v,lt_of_not_ge fun g => r k t g z⟩
  have := u.trans (card_le_card b)
  rw [Nat.card_Ioo] at this
  have q : 0<later n := Nat.two_pow_pos _
  omega

theorem shield (a : 2^128≤n) (o : Ordered (count n) (fun _ => True) f)
    (s : V⊆range (count n)) (c : ∀ i∈V,∀ k∈V,key (F f i)=key (F f k))
    (q : y∈bank f V i) (v : j∈V) {r} (u : r∈rows (F f j)) (e : word (atRow (F f j) r)=y)
    (l) (b : Bool) {z} (m : z∈lists f i) : Strong n z (out (atRow (F f j) r) l b) := by
  obtain ⟨k,t,h,w⟩ := future q
  obtain ⟨x,g,d⟩ := mem_image.mp w
  obtain ⟨j0,h0,z0⟩ := mem_biUnion.mp m
  have r0 := (o.1 j (mem_range.mp (s v))).1
  have r1 := (o.1 k (mem_range.mp (s t))).1
  have eq := same a (peerReal r0.1) (peerReal r1.1) (c j v k t) u g (e.trans d.symm) l
  have eq0 : out (atRow (F f j) r) l b=out (atRow (F f k) x) l b := by
    cases b;exact eq.1;exact eq.2
  rw [eq0]
  exact o.2 k (mem_range.mp (s t)) j0 ((mem_range.mp h0).trans_le h) z z0 _
    (IslandPortRatioLot.allRows a r1 (v:=pivot (f k).1) (x:=x)
      (peerReal r1.1).2.2 (mem_erase.mp g).2 l b)

def cost (n : ℕ) (Z : Finset ℕ) := (n+1)*2*(Z.card*factor n*(2*StripPreSpan.tol n))
theorem joint (a : 2^128≤n) (o : Ordered (count n) (fun _ => True) f)
    (s : V⊆range (count n)) (c : ∀ i∈V,∀ k∈V,key (F f i)=key (F f k))
    (h : E⊆V) (ne : E.Nonempty) {T Z : Finset ℕ} {d R : ℕ}
    (g : ∀ y∈T, (∀ j∈E,y∈bank f V j) ∧ ∃ W⊆V, E⊆W ∧ later n≤W.card ∧ Hidden f y W)
    (l : d+1≤cut n) (b : 2^((d+2)*E.card)*R + cost n Z<T.card) :
    ∃ W⊆T,R<W.card ∧ ForestJointSafe.Joint f E (Z∪lists f (E.max' ne)) W d := by
  let i := E.max' ne
  have u : i∈E := max'_mem ..
  have p (k) (w : k∈E) : real (F f k) := peerReal (o.1 k (mem_range.mp (s (h w)))).1.1
  let A := IslandPortRatioLotMask.hit (F f i) Z
  have size : A.card≤cost n Z := IslandPortRatioLotMask.countHit (p i u) Z
  have limit : 2^((d+2)*E.card)*R<(T \ A).card := by
    have := card_le_card_sdiff_add_card (s:=T) (t:=A);omega
  have allow (x) (t : x∈T \ A) : IslandPortRatioHiddenList.Safe f E (Z∪lists f i) x := by
    obtain ⟨w,v⟩ := mem_sdiff.mp t
    obtain ⟨f0,_,_,m,_,r,r0,e⟩ := g x w
    refine ⟨r,⟨fun j q => ⟨(r0 j (m q)).1,(r0 j (m q)).2.1,(r0 j (m q)).2.2.1⟩,
      fun j q k y => e j (m q) k (m y)⟩,?_⟩
    intro j q l0 b0 z z0
    have yes := shield a o s c (f0 i u) (h q) (r0 j (m q)).1 (r0 j (m q)).2.1 l0 b0 (z:=z)
    rcases z0 with ⟨y0,k0⟩|⟨k,k0,z1⟩
    · rcases mem_union.mp y0 with d0|d0
      · rw [e j (m q) i (m u)]
        exact IslandPortRatioLotMask.clear a (p i u) (r0 i (m u)).1
          (by rw [(r0 i (m u)).2.1];exact v) l0 b0 d0 k0
      exact yes d0
    have t0 : j ≤ i := le_max' _ _ q
    have t1 : 0<later n := Nat.two_pow_pos _
    exact yes (mem_biUnion.mpr ⟨k,mem_range.mpr (by omega),z1⟩)
  obtain ⟨W,t,x,q⟩ := ForestJointSafe.select a p (fun j w k v => c j (h w) k (h v)) ne allow l limit
  exact ⟨W,t.trans sdiff_subset,x,q⟩
#print axioms future
#print axioms shield
#print axioms joint
end
end StripPoolDelay
