-- Lean 4.30.0-rc2. Bring the later charged endpoints back into the same earlier table.
import StripPoolBatches
namespace StripPoolReturn
open ForestGateFamily GuardLinkFan Finset Classical GateTest Filter GuardDualSlope
open StripPoolSample StripPoolPolicy StripPoolBlind StripPoolOnline StripPoolWindow StripPoolRank
open IslandPortRatioPoolWord IslandPortRatioPalette IslandPortRatioOrdered ForestPoolPairs
open StripPoolTerminal StripPoolThreshold StripPoolLedger StripPoolBatches StripPoolAfter
noncomputable section
variable {n i j y : ℕ} {f : ℕ → Sample n} {V : Finset ℕ}
def mark (f : ℕ → Sample n) (j i y x : ℕ) :=
  x∈rows (F f j) ∧ word (atRow (F f j) x)=y ∧ (pivot (f j).1,x)∉(f j).2 ∧
  ∀ l b, out (atRow (F f j) x) l b∈lot (f i)
theorem witness (a : 2^128≤n) (o : Ordered (count n) (fun _ => True) f)
    (q : i<count n) (b : y∈debit f i j) : ∃ x,mark f j i y x := by
  obtain ⟨u,t⟩ := mem_filter.mp b
  obtain ⟨v,k,w⟩ := mem_filter.mp t
  have l := mem_range.mp v
  obtain ⟨x,x0,h⟩ := mem_image.mp w
  obtain ⟨z,u,e⟩ := mem_image.mp u
  obtain ⟨s,g⟩ := mem_filter.mp u
  have r : word (atRow (F f j) x)∈words (F f i) := mem_image.mpr ⟨z,s,e.trans h.symm⟩
  have eq := same a (peerReal (o.1 j (l.trans q)).1.1) (peerReal (o.1 i q).1.1)
    k x0 s (h.trans e.symm)
  refine ⟨x,x0,h,(IslandPortRatioLotPolicy.noRepeat a o q l k x0 r).1,?_⟩
  intro m d
  have d0 : out (atRow (F f j) x) m d=out (atRow (F f i) z) m d := by
    cases d;exact (eq m).1;exact (eq m).2
  rw [d0]
  exact StripPoolReal.endpoint a (o.1 i q).1 g m d

def Event (f : ℕ → Sample n) (j : ℕ) (T : Finset ℕ) :=
  ∃ r : ℕ → ℕ → ℕ,
    (∀ i∈T,∀ y∈debit f i j,mark f j i y (r i y)) ∧
    (∀ i∈T,∀ k∈T,i≠k → Disjoint (debit f i j) (debit f k j)) ∧
    ∀ i∈T,∀ k∈T,i≠k → ∀ y∈debit f i j,∀ z∈debit f k j,∀ l b m d,
      Strong n (out (atRow (F f j) (r i y)) l b) (out (atRow (F f j) (r k z)) m d)

theorem event (a : 2^128≤n) (o : Ordered (count n) (fun _ => True) f)
    (c : Chose (popular n) f (count n)) (s : V⊆range (count n))
    (g : ∀ i∈V,∀ k∈V,key (F f i)=key (F f k)) (j) : Event f j V := by
  choose! r h using fun i (t : i∈V) y (b : y∈debit f i j) =>
    witness a o (mem_range.mp (s t)) b
  have d (i) (t : i∈V) (l) (p : l∈V) (e : i<l) : Disjoint (debit f i j) (debit f l j) :=
    (terminal a o (mem_range.mp (s p)) e (g i t l p)).mono
      (filter_subset ..) ((filter_subset ..).trans (volume a o c (mem_range.mp (s p))).1)
  refine ⟨r,h,?_,?_⟩
  · intro i t k p e
    rcases lt_or_gt_of_ne e with b|b
    · exact d i t k p b
    exact (d k p i t b).symm
  intro i t k p e y u z v l b m d
  exact IslandPortRatioOrdered.rich o i (mem_range.mp (s t)) k (mem_range.mp (s p)) e
    _ ((h i t y u).2.2.2 l b) _ ((h k p z v).2.2.2 m d)

def Hub (n : ℕ) := ∃ (f : ℕ → Sample n) (V : Finset ℕ),
    Ordered (count n) (fun _ => True) f ∧ Chose (popular n) f (count n) ∧
    V⊆range (count n) ∧ 2^(46*height n/1000)<V.card ∧
    (∀ i∈V,∀ k∈V,key (F f i)=key (F f k)) ∧ (∀ i∈V,good f i) ∧
    (V.biUnion (finalWords f)).card=V.card*num n ∧
    (∃ i∈V,∀ m≤32,Block f V i m) ∧
    ∃ j<count n,∃ T⊆V, groups n<T.card ∧ total n<(fromRow f T j).card ∧
      (∀ i∈T,j < i ∧ key (F f j)=key (F f i) ∧ each n<(debit f i j).card) ∧ Event f j T

theorem result (a : 2^128≤n) (h : StripPoolPriority.Joint n) : Hub n := by
  obtain ⟨f,V,o,c,s,b,k,g,t,e⟩ := h
  obtain ⟨j,l,T,p,u,m,r⟩ := fan a o c s k g b
  exact ⟨f,V,o,c,s,b,k,g,t,e,j,l,T,p,u,m,r,
    event a o c (p.trans s) (fun i u j v => k i (p u) j (p v)) j⟩

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, 2^128≤n ∧ Hub n :=
  (StripPoolPriority.forced bad).mono fun _ h => ⟨h.1,result h.1 h.2⟩
#print axioms witness
#print axioms event
#print axioms result
#print axioms forced
end
end StripPoolReturn
