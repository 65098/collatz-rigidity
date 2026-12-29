-- Lean 4.30.0-rc2. Same ordered family, same key and same initial group for all 1..33.
import StripPoolOnline
namespace StripPoolWindow
open GuardDualTable GuardLinkFan GuardDualSlope ForestGateFamily Finset Classical GateTest Filter
open StripPoolFork StripPoolSample StripPoolAfter StripPoolPolicy StripPoolOnline
open IslandPortRatioPoolWord IslandPortRatioPoolMatch ForestPoolPairs IslandPortRatioPalette
open IslandPortRatioOrdered StripPoolDense StripPoolFrequent StripPoolBlind
noncomputable section
variable {n : ℕ}
theorem retain (a : 2^128≤n) {f : ℕ → Sample n}
    (o : Ordered (count n) (fun _ => True) f) {V : Finset ℕ} (s : V⊆range (count n))
    (c : ∀ i∈V,∀ k∈V,key (F f i)=key (F f k)) {y : ℕ}
    {E : Finset ℕ} (tE : E⊆V) (nonempty : E.Nonempty) (e : ∀ i∈E, y∈bank f V i) :
    ∃ W⊆V,E⊆W ∧ later n≤W.card ∧ Hidden f y W := by
  let H := hits (F f) V y
  have h : H⊆V := filter_subset ..
  have p (i) (u : i∈H) := (o.1 i (mem_range.mp (s (h u)))).1
  have d (i) (u : i∈H) : real (F f i) := peerReal (p i u).1
  have pick (i) (u : i∈H) : ∃ r∈rows (F f i),word (atRow (F f i) r)=y :=
    mem_image.mp (mem_filter.mp u).2
  choose! r t w using pick
  have share (i) (u : i∈H) (k) (v : k∈H) (j) (b : Bool) :
      out (atRow (F f i) (r i)) j b=out (atRow (F f k) (r k)) j b := by
    have e := same a (d i u) (d k v) (c i (h u) k (h v)) (t i u) (t k v)
      ((w i u).trans (w k v).symm) j
    cases b;exact e.1;exact e.2
  have sub : E⊆H := by
    intro i v
    exact mem_filter.mpr ⟨tE v,(mem_filter.mp (e i v)).1⟩
  have ne : H.Nonempty := nonempty.mono sub
  have late (i) (v : i∈E) :
      later n ≤ (StripPoolOverlap.next V (fun x => words (F f x)) i y).card :=
    (mem_filter.mp (e i v)).2
  let k := H.max' ne
  have u : k∈H := max'_mem .. 
  have limit := mem_range.mp (s (h u))
  have inside (i) (v : i∈E) : i<k := by
    obtain ⟨j,t⟩ := card_pos.mp ((show 0<later n from Nat.two_pow_pos _).trans_le (late i v))
    obtain ⟨l,g,b⟩ := mem_filter.mp t
    exact g.trans_le (le_max' H j (mem_filter.mpr ⟨l,b⟩))
  refine ⟨H.erase k,(erase_subset ..).trans h,fun i v => mem_erase.mpr ⟨(inside i v).ne,sub v⟩,
    ?_,r,?_,fun i t0 j t1 => share i (mem_erase.mp t0).2 j (mem_erase.mp t1).2⟩
  · obtain ⟨i,t0⟩ := nonempty
    have m : StripPoolOverlap.next V (fun x => words (F f x)) i y⊆H.erase i := by
      intro j p
      obtain ⟨v,l,z⟩ := mem_filter.mp p
      exact mem_erase.mpr ⟨l.ne',mem_filter.mpr ⟨v,z⟩⟩
    rw [card_erase_of_mem u,←card_erase_of_mem (sub t0)]
    exact (late i t0).trans (card_le_card m)
  intro i q
  obtain ⟨ne,v⟩ := mem_erase.mp q
  have lt : i<k := lt_of_le_of_ne (le_max' H i v) ne
  have far (j) (b : Bool) (z) (z0 : z∈lot (f i)) :
      Strong n z (out (atRow (F f i) (r i)) j b) := by
    rw [share i v k u]
    exact o.2 k limit i lt z z0 _ (IslandPortRatioLot.allRows a (p k u)
      (v:=pivot (f k).1) (x:=r k) (d k u).2.2 (mem_erase.mp (t k u)).2 j b)
  refine ⟨t i v,w i v,?_,far⟩
  intro e
  exact (far 0 false _ (StripPoolReal.endpoint a (p i v) e 0 false)).1
    ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩


def Block (f : ℕ → Sample n) (V : Finset ℕ) (i m : ℕ) :=
  ∃ E⊆V,E.card=m+1 ∧ i∈E ∧ ∃ Y : Finset ℕ,StripPoolRates.floor n m<Y.card ∧
    ∀ y∈Y,(∀ j∈E,y∈bank f V j) ∧ ∃ W⊆V,E⊆W ∧ later n≤W.card ∧ Hidden f y W
def Output (r : Rule n) :=
  ∃ (f : ℕ → Sample n) (V : Finset ℕ), Ordered (count n) (fun _ => True) f ∧
    Chose r f (count n) ∧ V⊆range (count n) ∧ 2^(46*height n/1000)<V.card ∧
    (∀ i∈V,∀ k∈V,key (F f i)=key (F f k)) ∧ ∃ i∈V,∀ m≤32, Block f V i m

theorem result (h : Ready n) {r : Rule n} (p : allowed r) : Output r := by
  obtain ⟨f,o,u,_⟩ := build h p le_rfl
  have d (i) (u : i<count n) : real (F f i) := peerReal (o.1 i u).1.1
  obtain ⟨V,s,b,c⟩ := StripPoolDense.extract h.1 d
  obtain ⟨D,t,l,g,w,q,j⟩ := StripPoolRates.rates h.1 b
  have e (i) (v : i∈V) := supply h.1 (d i (mem_range.mp (s v)))
  obtain ⟨i,v,k⟩ := StripPoolRepeat.block V (range (2^bits n)) (fun i => words (F f i))
    (StripPoolRates.size n) D (later n) t (fun i u => ⟨(e i u).1,l.trans (e i u).2⟩)
    (by rw [card_range];exact g) w ((Nat.two_pow_pos _).trans b)
    (Nat.two_pow_pos _) (by omega)
  refine ⟨f,V,o,u,s,b,c,i,v,?_⟩
  intro m m0
  obtain ⟨E,a,e0,b0,Y,l0,k0⟩ := k m (by omega)
  rw [j] at l0
  exact ⟨E,a,e0,b0,Y,StripPoolRates.gain h.1 m0 l0,
    fun y t => ⟨k0 y t,retain h.1 o s c a ⟨i,b0⟩ (k0 y t)⟩⟩

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, 2^128≤n ∧ ∀ r : Rule n,allowed r → Output r :=
  (StripPoolFork.forced bad).mono fun _ h => ⟨h.1,fun _ p => result h p⟩
#print axioms retain
#print axioms result
#print axioms forced
end
end StripPoolWindow
