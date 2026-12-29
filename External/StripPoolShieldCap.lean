-- Lean 4.30.0-rc2. Adapt ForestTopOne.one without a stripe or an upper endpoint exclusion.
import StripPoolShieldResult
namespace StripPoolShieldCap
open StripPoolShield StripPoolShieldHistory StripPoolShieldJoint
open GuardLinkTopWindow FloorVisits StripPoolPhase
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open ForestJointSafe IslandPortRatioPalette IslandPortRatioRelay StripNearTest StripPoolAfter
open GuardDualSlope IslandPortRatioPoolWord Finset Classical GuardLinkJumpExtreme
open StripPoolPolicy IslandPortRatioFineJoint IslandPortRatioFinePack StripPoolOnline
open IslandPortRatioOrdered StripPoolVisit StripPoolDynamic GuardDualTable Filter GateTest
noncomputable section
variable {n a x z v : ℕ} {f : ℕ → Sample n} {W E U I Y : Finset ℕ}
  {r : ℕ → ℕ → ℕ}

def Seen (n : ℕ) (U : Finset ℕ) (z : ℕ) :=
  ∃ x t, Landing (2^height n) x z t ∧ t≤M n ∧ ∃ p≤depth n,∃ l : ℕ,3^p*(2^l*x)∈U
theorem apart (h : wide n U) (s : Shield n z v) (b : Seen n U z) (c : Seen n U v) : False := by
  obtain ⟨x,t,L,g,p,P,l,e⟩ := b
  obtain ⟨y,u,R,w,q,Q,m,d⟩ := c
  exact s.2 x t y u L R g w p P q Q l m (h _ e _ d)

theorem different (o : History (count n) f) {i j : ℕ}
    (u : i<count n) (v : j<count n) (ne : i≠j)
    (z) (a : z∈lot (f i)) (w) (b : w∈lot (f j)) : Shield n z w := by
  rcases lt_or_gt_of_ne ne with e|e
  · exact o.2 j v i e z a _ (small (o.1 j v).1 b)
  exact StripPoolShield.symm (o.2 i u j e w b _ (small (o.1 i u).1 a))

theorem allLots (o : History (count n) f) (s : I⊆range (count n)) (h : wide n U)
    (hits : ∀ i∈I,∃ z∈lot (f i),Seen n U z) : I.card≤1 := by
  apply card_le_one.mpr
  intro i u j v
  by_contra ne
  obtain ⟨z,a,b⟩ := hits i u
  obtain ⟨w,c,d⟩ := hits j v
  exact apart h (different o (mem_range.mp (s u)) (mem_range.mp (s v)) ne z a w c) b d

def Limit (f : ℕ → Sample n) (E W : Finset ℕ) (r : ℕ → ℕ → ℕ) :=
  ∀ m∈E,∀ U : Finset ℕ, wide n U → ∀ I⊆range (m+1), ∀ Y⊆W,
  (∀ i∈I,∃ z∈lot (f i),Seen n U z) →
  (∀ x∈Y,∃ i∈E,∃ j b,Seen n U (out (atRow (F f i) (r x i)) j b)) →
  I.card + Y.card ≤ 1

theorem one (o : History (count n) f) (s : E⊆range (count n))
    (c : Protected f E W 0) (g : ∀ x∈W,RowsAt f x E (r x))
    (l : ∀ x∈W,∀ j∈E,∀ b d,∀ k, k ≤ j → ∀ z∈lot (f k),
      Shield n z (out (atRow (F f j) (r x j)) b d)) : Limit f E W r := by
  intro m M U h I sub Y y H G
  choose! z Z b using H
  choose! i u j d t using G
  have q (w) (w0 : w∈I) : w≤m := Nat.le_of_lt_succ (mem_range.mp (sub w0))
  have q0 (w) (w0 : w∈I) : w<count n := (q w w0).trans_lt (mem_range.mp (s M))
  let v := fun x => out (atRow (F f m) (r x m)) (j x) (d x)
  have ve (x) (X : x∈Y) : Seen n U (v x) := by
    unfold v
    rw [(g x (y X)).2 m M (i x) (u x X) (j x) (d x)]
    exact t x X

  let A := fun _ : ℕ => ()
  let B := fun _ : ℕ => ()
  have ai : Set.InjOn A ↑I := by
    intro w a1 k a2 e
    by_contra ne
    exact apart h
      (different o (q0 w a1) (q0 k a2) ne _ (Z w a1) _ (Z k a2)) (b w a1) (b k a2)
  have bi : Set.InjOn B ↑Y := by
    intro x X w R e
    by_contra ne
    have r0 := (g x (y X)).1 m M
    have r1 := (g w (y R)).1 m M
    exact apart h
      ((c x (y X) w (y R) ne m M m M _ r0.1 _ r1.1 r0.2.1 r1.2.1 _ _).1 _ _)
      (ve x X) (ve w R)
  have ab : Disjoint (I.image A) (Y.image B) := by
    apply disjoint_left.mpr
    intro w X V
    obtain ⟨k,K,rfl⟩ := mem_image.mp X
    obtain ⟨x,R,e⟩ := mem_image.mp V
    exact apart h
      (l x (y R) m M (j x) (d x) k (q k K) _ (Z k K)) (b k K) (ve x R)
  rw [←card_image_of_injOn ai,←card_image_of_injOn bi,←card_union_of_disjoint ab]
  exact (card_le_univ _).trans (by simp)
#print axioms one
#print axioms allLots
end
end StripPoolShieldCap
