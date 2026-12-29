-- Lean 4.30.0-rc2. Extract a large set of actual terminal records with common jump tests.
import StripPoolMixed
namespace StripPoolMap
open ForestGateFamily ForestPoolPairs IslandPortRatioPoolWord IslandPortRatioPalette
open GuardDualSlope GuardLinkWordBand StripPoolSample StripPoolPolicy StripPoolBlind
open StripPoolLedger StripPoolBatches StripPoolReturn StripPoolRank StripPoolCross
open StripPoolBand StripPoolMixed StripPoolOnline StripPoolTerminal
open IslandPortRatioOrdered StripPoolAfter Finset Classical
noncomputable section
variable {n j : ℕ} {f : ℕ → Sample n} {T : Finset ℕ}
structure MapRow where
  batch : ℕ
  first : ℕ
  last : ℕ
deriving Inhabited
def DataAt (f : ℕ → Sample n) (j : ℕ) (T : Finset ℕ) (y : ℕ) (r : MapRow) :=
  r.batch∈T ∧ y∈debit f r.batch j ∧ mark f j r.batch y r.first ∧
  r.last∈stops f r.batch ∧ word (atRow (F f r.batch) r.last)=y
def lift (f : ℕ → Sample n) (j : ℕ) (r : MapRow) :=
  delta (F f j) (F f r.batch) r.first r.last
def Pairwise (f : ℕ → Sample n) (j : ℕ) (x y : MapRow) :=
  recd (F f x.batch)=recd (F f y.batch) ∧
  (2:ℤ)^precision n*|lift f j x-lift f j y|<2^cut n ∧
  Rule (F f j) (F f x.batch) (F f y.batch) x.first y.first x.last y.last (precision n) ∧
  (x.batch≠y.batch → ∀ l b m d,
    Strong n (out (atRow (F f j) x.first) l b) (out (atRow (F f j) y.first) m d))
theorem select (a : 2^128≤n) (o : Ordered (count n) (fun _ => True) f)
    (p : j<count n) (s : T⊆range (count n))
    (k : ∀ i∈T,key (F f j)=key (F f i)) (b : total n<(fromRow f T j).card) :
    ∃ W⊆fromRow f T j,2*bulk n<W.card ∧ ∃ r : ℕ → MapRow,
      (∀ y∈W,DataAt f j T y (r y)) ∧ ∀ x∈W,∀ y∈W, Pairwise f j (r x) (r y) := by
  have pick (y) (u : y∈fromRow f T j) : ∃ r,DataAt f j T y r := by
    obtain ⟨i,t,g⟩ := mem_biUnion.mp u
    obtain ⟨x,h⟩ := witness a o (mem_range.mp (s t)) g
    obtain ⟨z,w,e⟩ := mem_image.mp (mem_filter.mp g).1
    exact ⟨⟨i,x,z⟩,t,g,h,w,e⟩
  choose! r t using pick
  have wordEq (y) (u : y∈fromRow f T j) :
      word (atRow (F f j) (r y).first)=word (atRow (F f (r y).batch) (r y).last) :=
    (t y u).2.2.1.2.1.trans (t y u).2.2.2.2.symm
  obtain ⟨W,g,h,w⟩ := chooseKey a b (fun y => recd (F f (r y).batch)) (fun y => lift f j (r y))
    (fun y u => window (wordEq y u))
  refine ⟨W,g,h,r,fun y u => t y (g u),?_⟩
  intro x u y v
  obtain ⟨e,l⟩ := w x u y v
  obtain ⟨i,_,A,t0,_⟩ := t x (g u)
  obtain ⟨m,_,B,t1,_⟩ := t y (g v)
  have t2 := mem_range.mp (s i)
  have t3 := mem_range.mp (s m)
  have d (i) (q : i<count n) : real (F f i) := peerReal (o.1 _ q).1.1
  exact ⟨e,l,mixed a (d j p) (d _ t2) (d _ t3) (k _ i) (k _ m) e A.1 B.1
    (mem_filter.mp t0).1 (mem_filter.mp t1).1 (wordEq x (g u)) (wordEq y (g v)) l,
    fun ne j b k c => IslandPortRatioOrdered.rich o _ t2 _ t3 ne _
      (A.2.2.2 j b) _ (B.2.2.2 k c)⟩

#print axioms select
end
end StripPoolMap
