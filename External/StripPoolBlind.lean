-- Lean 4.30.0-rc2. Even an arbitrary local choice of 2^(.937 B) protected nonpivots
-- leaves many frequently shared actual rows unselected on the very same family.
import StripPoolDense
import IslandPortRatioLot
namespace StripPoolBlind
open GuardDualTable GuardLinkFan GuardDualSlope ForestGateFamily Finset Classical GateTest Filter
open StripPoolFork StripPoolTrace StripPoolSample StripPoolCharge StripPoolAfter StripPoolPolicy
open IslandPortRatioPoolWord IslandPortRatioPoolMatch ForestPoolPairs IslandPortRatioPalette
open IslandPortRatioOrdered StripPoolDense
noncomputable section
variable {n : ℕ}
theorem ordered (h : Ready n) {pol : Policy n} (p : Can pol) : ∃ f : ℕ → Sample n, Ordered (count n) (Done pol) f ∧
    ∀ i<count n,(lot (f i)).card≤(num n+1)*fee n := by
  apply IslandPortRatioOrdered.pack h.1 _ (StripPoolPolicy.prices h.1)
  intro U u
  obtain ⟨F,j,r,k,L,R,z,D,g⟩ := h.2 U
  let Q : FanData n := ⟨U,F,j,r,k,L,R,z,D⟩
  have b : Good Q := ⟨by change U.card≤room n;omega,g⟩
  obtain ⟨W,t,l,d⟩ := p Q b
  refine ⟨sample Q W,⟨b,?_⟩,⟨W,t,l,d,rfl⟩,?_,Subset.rfl⟩
  · intro e v
    obtain ⟨i,m,rfl⟩ := mem_image.mp v
    have s := peerReal b
    refine ⟨s.2.2,?_⟩
    rcases mem_insert.mp m with rfl|c
    · exact (g.2.2.2.2.2.2.1 _ s.2.2).2.1
    exact (mem_erase.mp (t c)).2
  apply card_image_le.trans
  apply (card_insert_le ..).trans
  exact Nat.add_le_add_right l.le _

def F (f : ℕ → Sample n) (i : ℕ) := peer (f i).1
def Hidden (f : ℕ → Sample n) (y : ℕ) (W : Finset ℕ) :=
  ∃ r : ℕ → ℕ, (∀ i∈W, r i∈rows (F f i) ∧ word (atRow (F f i) (r i))=y ∧
    (pivot (f i).1,r i)∉(f i).2 ∧
    ∀ j b,∀ z∈lot (f i),Strong n z (out (atRow (F f i) (r i)) j b)) ∧
    ∀ i∈W,∀ k∈W,∀ j b,out (atRow (F f i) (r i)) j b=out (atRow (F f k) (r k)) j b

theorem hide (a : 2^128≤n) {pol : Policy n} {f : ℕ → Sample n}
    (o : Ordered (count n) (Done pol) f) {V : Finset ℕ} (s : V⊆range (count n))
    (c : ∀ i∈V,∀ k∈V,key (F f i)=key (F f k)) {y : ℕ}
    (b : deg n+(n+1)*2<(hits (F f) V y).card) :
    ∃ W⊆V,deg n<W.card ∧ Hidden f y W := by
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
  have ne : H.Nonempty := card_pos.mp ((Nat.zero_le _).trans_lt b)
  let k := H.max' ne
  have u : k∈H := max'_mem .. 
  have limit := mem_range.mp (s (h u))
  refine ⟨H.erase k,(erase_subset ..).trans h,?_,r,?_,fun i t0 j t1 =>
    share i (mem_erase.mp t0).2 j (mem_erase.mp t1).2⟩
  · rw [card_erase_of_mem u];unfold H;omega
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

def Result (pol : Policy n) := ∃ (f : ℕ → Sample n) (V Y : Finset ℕ),
    Ordered (count n) (Done pol) f ∧ V⊆range (count n) ∧ 2^(46*height n/1000)<V.card ∧
    (∀ i∈V,∀ k∈V,key (F f i)=key (F f k)) ∧ N n-1≤2*Y.card ∧
    ∀ y∈Y, ∃ W⊆V,deg n<W.card ∧ Hidden f y W
theorem applyPolicy (h : Ready n) (pol : Policy n) (p : Can pol) : Result pol := by
  obtain ⟨f,o,_⟩ := ordered h p
  have d (i) (u : i<count n) : real (F f i) := peerReal (o.1 i u).1.1
  obtain ⟨V,s,b,c⟩ := StripPoolDense.extract h.1 d
  obtain ⟨Y,l,t⟩ := heavy (f:=F f) h.1 b (fun i u => d i (mem_range.mp (s u)))
  exact ⟨f,V,Y,o,s,b,c,l,fun y z => hide h.1 o s c (t y z)⟩
theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, Can (n:=n) (fun _ _ => True) ∧ ∀ pol : Policy n, Can pol → Result pol :=
  (StripPoolFork.forced bad).mono fun _ h => ⟨can h.1,applyPolicy h⟩

#print axioms ordered
#print axioms hide
#print axioms applyPolicy
#print axioms forced
end
end StripPoolBlind
