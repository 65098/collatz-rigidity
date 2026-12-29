-- Lean 4.30.0-rc2. Simultaneous across the very same rows as Joint.
import GuardLinkJumpSafe
namespace GuardLinkJumpBatch
open ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind StripNearTest StripPoolAfter
open GuardLinkPoolPhase GuardLinkJumpSafe GuardLinkJump ForestJointSafe
open IslandPortRatioPoolWord IslandPortRatioPoolMatch IslandPortRatioPalette IslandPortRatioRelay
open GuardDualSlope GuardDualTable StripTriStamp Finset Classical
noncomputable section
variable {n : ℕ} {P Q : Pair n} {x y X Y : ℕ}
def rule (P Q : Pair n) (x y X Y d : ℕ) :=
  ∀ j b l c,changeAt P Q x y X Y j b →
    ∀ u v : ℤ,0<u → 0<v → ratio (slot P x y j b) (slot P x y l c) u v →
    min u v ≤ 2^d*(radix n:ℤ) →
    (changeAt P Q x y X Y l c ↔ v*(slot P x y l c).Y=u*(slot P x y j b).Y)
theorem batch {f : ℕ → Sample n} {E Z W : Finset ℕ} {d : ℕ}
    (p : ∀ i∈E, real (F f i)) (k : ∀ i∈E,∀ j∈E,key (F f i)=key (F f j))
    (h : Joint f E Z W d) :
    ∃ r : ℕ → ℕ → ℕ, (∀ x∈W, RowsAt f x E (r x) ∧ ∀ i∈E,∀ j b,∀ z,
      (z∈Z ∧ z∈shell n ∨ ∃ k, k ≤ i ∧ z∈lot (f k)) →
      Strong n z (out (atRow (F f i) (r x i)) j b)) ∧
      ∀ i∈E,∀ q∈E,∀ x∈W,∀ y∈W,
        rule (F f i) (F f q) (r x i) (r y i) (r x q) (r y q) d := by
  obtain ⟨r,g,e⟩ := h
  refine ⟨r,g,?_⟩
  intro i a q t x A y B
  have L := (g x A).1
  have R := (g y B).1
  have w (j b) := spec (p i a) (p q t) (k i a q t)
    (L.1 i a).1 (R.1 i a).1 (L.1 q t).1 (R.1 q t).1
    (L.2 i a q t j b) (R.2 i a q t j b) (e i a q t x A y B j b)
  intro j b l c a0 u v U V r0 s
  exact (w l c).2.trans (sync ((w j b).2.mp a0) r0 U V (by positivity)
    (w j b).1 (w l c).1 s)
#print axioms batch
end
end GuardLinkJumpBatch
