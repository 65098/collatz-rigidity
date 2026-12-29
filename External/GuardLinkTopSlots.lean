-- Lean 4.30.0-rc2. Adapt ForestTopOne to a wide window and a decreasing set of clock pairs.
import GuardLinkTopPair
namespace GuardLinkTopSlots
open GuardLinkTopPair GuardLinkTopWindow FloorVisits Clock24
open StripPoolFour
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open ForestJointSafe IslandPortRatioPalette IslandPortRatioRelay StripNearTest StripPoolAfter
open GuardDualSlope IslandPortRatioPoolWord Finset Classical GuardLinkJumpExtreme
open StripPoolPolicy IslandPortRatioFineJoint IslandPortRatioFinePack StripPoolOnline
open IslandPortRatioOrdered StripPoolVisit StripPoolDynamic GuardDualTable Filter GateTest
noncomputable section
variable {n a x z v : ℕ} {f : ℕ → Sample n} {W E U I Y : Finset ℕ}
  {r : ℕ → ℕ → ℕ}
def Stripe (free : Bool) (P : ℕ → ℕ → Prop) :=
  ∀ t i u j,P t i → P u j → t < u → free=false ∧ j ≤ i

def Touch (n : ℕ) (U : Finset ℕ) (z : ℕ) (P : ℕ → ℕ → Prop) :=
  ∃ x t l : ℕ, Landing (2^height n) x z t ∧ t≤M n ∧ 2^l*x∈U ∧ P (t+l) (odds x t)

theorem apart (a0 : 2^128≤n) (h : wide n U) {free : Bool} {P : ℕ → ℕ → Prop}
    (test : Stripe free P) (Z : z∈shell n) (V : v∈shell n)
    (s : Strong n z v) (b : Touch n U z P) (c : Touch n U v P)
    (lo : free=false → z+margin n<2^height n) (hi : free=false → v+margin n<2^height n) : False := by
  obtain ⟨x,t,l,L,g,k,e⟩ := b
  obtain ⟨y,u,m,R,w,q,d⟩ := c
  rcases lt_trichotomy (t+l) (u+m) with r|r|r
  · have y0 := test _ _ _ _ e d r
    exact y0.2.not_gt (increasing a0 V (lo y0.1) R L w (h _ q _ k) r)
  · exact noTime a0 s Z V L R g w (h _ k _ q) r
  have y0 := test _ _ _ _ d e r
  exact y0.2.not_gt (increasing a0 Z (hi y0.1) L R g (h _ k _ q) r)

theorem time (t : ℕ) : Stripe true (fun u _ => u=t) :=
  fun _ _ _ _ a b h => False.elim (by omega)
theorem odd (i : ℕ) : Stripe false (fun _ j => j=i) :=
  fun _ _ _ _ a b _ => ⟨rfl,b.le.trans a.ge⟩
theorem sum (m : ℕ) : Stripe false (fun t i => t+i=m) :=
  fun _ _ _ _ a b h => ⟨rfl,by omega⟩

def Limit (f : ℕ → Sample n) (E W : Finset ℕ) (r : ℕ → ℕ → ℕ) :=
  ∀ m∈E,∀ U : Finset ℕ, wide n U → ∀ free P, Stripe free P → ∀ I⊆range (m+1),
  (∀ i∈I,∀ z∈lot (f i),free=false → z+margin n<2^height n) → ∀ Y⊆W,
  (∀ i∈I,∃ z∈lot (f i),Touch n U z P) →
  (∀ x∈Y,∃ i∈E,∃ j b,Touch n U (out (atRow (F f i) (r x i)) j b) P) →
  I.card + Y.card ≤ 1

theorem one (a0 : 2^128≤n) (o : Ordered (count n) (fun _ => True) f)
    (s : E⊆range (count n)) (p : ∀ i∈E, real (F f i))
    (c : Complex f E W 0) (g : ∀ x∈W,RowsAt f x E (r x)) (l : Guarded f E W r)
    (top : ∀ x∈W,∀ i∈E,∀ j b, out (atRow (F f i) (r x i)) j b + margin n < 2^height n) :
    Limit f E W r := by
  intro m M U h free P test I sub low Y y H G
  choose! z Z b using H
  choose! i u j d t using G
  have q (w) (w0 : w∈I) : w≤m := Nat.le_of_lt_succ (mem_range.mp (sub w0))
  have q0 (w) (w0 : w∈I) : w<count n := (q w w0).trans_lt (mem_range.mp (s M))
  let v := fun x => out (atRow (F f m) (r x m)) (j x) (d x)
  have ve (x) (X : x∈Y) : Touch n U (v x) P := by
    unfold v
    rw [(g x (y X)).2 m M (i x) (u x X) (j x) (d x)]
    exact t x X
  have z0 (w) (w0 : w∈I) := StripPoolSample.inside a0 (o.1 _ (q0 w w0)).1 (Z w w0)
  have v0 (x) (X : x∈Y) := StripPoolFour.inside a0 (info (p m M) ((g x (y X)).1 m M).1 (j x)).1 (j x) (d x)
  have z1 (w) (w0 : w∈I) := low w w0 _ (Z w w0)
  have v1 (x) (X : x∈Y) : free=false → v x+margin n<2^height n := fun _ : free=false => top x (y X) m M (j x) (d x)
  let A := fun _ : ℕ => ()
  let B := fun _ : ℕ => ()
  have ai : Set.InjOn A ↑I := by
    intro w a1 k a2 e
    by_contra ne
    exact apart a0 h test (z0 w a1) (z0 k a2)
      (rich o w (q0 w a1) k (q0 k a2) ne _ (Z w a1) _ (Z k a2)) (b w a1) (b k a2) (z1 w a1) (z1 k a2)
  have bi : Set.InjOn B ↑Y := by
    intro x X w R e
    by_contra ne
    have r0 := (g x (y X)).1 m M
    have r1 := (g w (y R)).1 m M
    exact apart a0 h test (v0 x X) (v0 w R)
      ((c x (y X) w (y R) ne m M m M _ r0.1 _ r1.1 r0.2.1 r1.2.1 _ _).1 _ _)
      (ve x X) (ve w R) (v1 x X) (v1 w R)
  have ab : Disjoint (I.image A) (Y.image B) := by
    apply disjoint_left.mpr
    intro w X V
    obtain ⟨k,K,rfl⟩ := mem_image.mp X
    obtain ⟨x,R,e⟩ := mem_image.mp V
    exact apart a0 h test (z0 k K) (v0 x R)
      (l x (y R) m M (j x) (d x) k (q k K) _ (Z k K)) (b k K) (ve x R) (z1 k K) (v1 x R)
  rw [←card_image_of_injOn ai,←card_image_of_injOn bi,←card_union_of_disjoint ab]
  exact (card_le_univ _).trans (by simp)
#print axioms one
end
end GuardLinkTopSlots
