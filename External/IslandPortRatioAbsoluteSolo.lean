-- Lean 4.30.0-rc2. Every shared hit at a fixed odd level excludes all earlier lots and all other words.
import IslandPortRatioAbsoluteEdge
namespace IslandPortRatioAbsoluteSolo
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open StripNearTest StripPoolAfter GuardDualSlope IslandPortRatioPoolWord Finset Classical
open StripPoolPolicy IslandPortRatioFineJoint IslandPortRatioOrdered StripPoolVisit StripPoolDynamic
open IslandPortRatioAbsoluteEdge IslandPortRatioAbsoluteHit
noncomputable section
variable {n k : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E W Z : Finset ℕ}
def Solo (f : ℕ → Sample n) (r : ℕ → ℕ → ℕ) (E W : Finset ℕ) :=
  ∀ D,Narrow n D → ∀ q x,x∈W → ∀ z,Realized f r E x z → Hits n D z q →
    (∀ i,Before E i → ∀ v∈lot (f i),¬Hits n D v q) ∧
    (∀ y∈W,∀ w,Realized f r E y w → Hits n D w q → x=y)
theorem solo (a : 2^128≤n) (o : Ordered (count n) (fun _ => True) f)
    (e : E⊆range (count n)) (p : ∀ j∈E, real (F f j))
    (g : ∀ x∈W,RowsAt f x E (r x)) (s : Safe f r E W) (c : Complex f E W k)
    (edge : ∀ x∈W,∀ j∈E,∀ l b,∀ z∈ends n,Apart n z (out (atRow (F f j) (r x j)) l b)) :
    Solo f r E W := by
  have sh (x) (X : x∈W) (z) (h : Realized f r E x z) : z∈shell n := by
    obtain ⟨i,I,l,b,rfl⟩ := h
    have P := p i I
    have Q := P.1.2.2.2.2.2.2.2.1 (F f i).v P.2.2
    exact (ForestPoolAvoid.far a Q P.2.1 (mem_erase.mp ((g x X).1 i I).1).2 l b).1
  intro D N q x X z m b
  have t : ∀ w∈ends n,Apart n w z := by
    obtain ⟨i,I,l,b0,rfl⟩ := id m
    exact edge x X i I l b0
  constructor
  · intro i I v V H
    have u : i<count n := by
      obtain ⟨j,J,h⟩ := id I
      exact h.trans_lt (mem_range.mp (e J))
    exact IslandPortRatioAbsoluteEdge.unique a N (sh x X z m)
      (StripPoolSample.inside a (o.1 i u).1 V) (StripPoolAfter.symm (apart g s X m I V)) t b H
  intro y Y w l H
  by_contra ne
  apply IslandPortRatioAbsoluteEdge.unique a N (sh x X z m) (sh y Y w l) _ t b H
  obtain ⟨i,I,j,r0,rfl⟩ := m
  obtain ⟨a,A,k,r1,rfl⟩ := l
  have u := (g x X).1 i I
  have v := (g y Y).1 a A
  exact (c x X y Y ne i I a A _ u.1 _ v.1 u.2.1 v.2.1 j r0).1 k r1
#print axioms solo
end
end IslandPortRatioAbsoluteSolo
