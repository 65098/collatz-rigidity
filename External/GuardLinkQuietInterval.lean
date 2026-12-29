-- Lean 4.30.0-rc2. Exact characterization of mixed connectivity inside an arithmetic fiber.
import GuardLinkQuietFiber
import ForestQuietInterval
namespace GuardLinkQuietInterval
open GuardLinkQuietFiber
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardLinkJumpSafe GuardLinkJumpBatch GuardLinkJump GuardLinkJumpBox GuardLinkPoolPhase
open IslandPortRatioPalette IslandPortRatioRelay GuardDualSlope IslandPortRatioPoolWord
open Finset Classical StripTriStamp GuardLinkJumpNetwork GuardLinkJumpClosure GuardLinkJumpGlobal
open GuardLinkJumpChain GuardLinkQuietOrder GuardLinkJumpExtreme GuardLinkQuietGrid
noncomputable section
variable {n d w O T : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E W : Finset ℕ}
    {x y z a m : ℕ} {i j : Arm n}
theorem restrictPath (g : ∀ z∈W, RowsAt f z E (r z))
    (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q))
    (R : Rules f r E W d) (A : a∈E) (l : 3*w≤d)
    (b : Box (F f a) O T w i) (c : Box (F f a) O T w j)
    (h : Reach f r E W i j x y)
    (e : potential f r a O T w i j z=potential f r a O T w i j x) :
    Reach f r E (fiber f r W a O T w i j z) i i x y := by
  induction h with
  | refl => exact .refl _
  | symm _ _ t ih => exact .symm _ _ (ih (e.trans (path g k R A l b c t).symm))
  | trans _ _ _ t _ ih jh => exact .trans _ _ _ (ih e) (jh (e.trans (path g k R A l b c t)))
  | rel x y h =>
    have q := conserved g k R A l b c h
    exact .rel _ _ ⟨mem_filter.mpr ⟨h.1,e⟩,mem_filter.mpr ⟨h.2.1,e.trans q⟩,h.2.2.1,h.2.2.1⟩
theorem extendPath (p : ∀ m∈E,real (F f m)) (g : ∀ z∈W, RowsAt f z E (r z))
    (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q))
    (A : a∈E) (b : Box (F f a) O T w i) (c : Box (F f a) O T w j)
    (h : Reach f r E (fiber f r W a O T w i j z) i i x y) :
    Reach f r E W i j x y := by
  induction h with
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih jh => exact .trans _ _ _ ih jh
  | rel x y h =>
    obtain ⟨X,e⟩ := mem_filter.mp h.1
    obtain ⟨Y,v⟩ := mem_filter.mp h.2.1
    exact .rel _ _ ⟨X,Y,h.2.2.1,GuardLinkQuietFiber.transfer p g k A b c X Y (e.symm.trans v) h.2.2.1⟩

theorem interval (a0 : 2^128≤n) (p : ∀ m∈E,real (F f m)) (g : ∀ z∈W, RowsAt f z E (r z))
    (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q))
    (R : Rules f r E W d) (A : a∈E) (l : 3*w≤d)
    (b : Box (F f a) O T w i) (c : Box (F f a) O T w j)
    (h : Reach f r E W i j x y) (Z : z∈W) (M : m∈E)
    (L : less f r m i x z) (U : less f r m i z y) :
    Reach f r E W i j x z ↔ potential f r a O T w i j x=potential f r a O T w i j z := by
  refine ⟨path g k R A l b c,fun e => ?_⟩
  have t := restrictPath g k R A l b c h (z:=x) rfl
  have G : ∀ z∈fiber f r W a O T w i j x, RowsAt f z E (r z) :=
    fun v V => g v (mem_filter.mp V).1
  exact extendPath p g k A b c (ForestQuietInterval.interval a0 p G (mem_filter.mpr ⟨Z,e⟩) M t L U)
#print axioms interval
end
end GuardLinkQuietInterval
