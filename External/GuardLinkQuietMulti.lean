-- Lean 4.30.0-rc2. Separate paths and a single simultaneous path are distinguished.
import GuardLinkQuietInterval
import ForestQuietInterval
namespace GuardLinkQuietMulti
open GuardLinkQuietFiber
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardLinkJumpSafe GuardLinkJumpBatch GuardLinkJump GuardLinkJumpBox GuardLinkPoolPhase
open IslandPortRatioPalette IslandPortRatioRelay GuardDualSlope IslandPortRatioPoolWord
open Finset Classical StripTriStamp GuardLinkJumpNetwork GuardLinkJumpClosure GuardLinkJumpGlobal
open GuardLinkJumpChain GuardLinkQuietOrder GuardLinkJumpExtreme GuardLinkQuietGrid
noncomputable section
variable {n d w O T : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E W : Finset ℕ}
    {x y z a m : ℕ} {i j : Arm n}
variable {C : Finset (Arm n)}
def simultaneous (f : ℕ → Sample n) (r : ℕ → ℕ → ℕ) (E W : Finset ℕ) (i : Arm n)
    (C : Finset (Arm n)) (x y : ℕ) :=
  x∈W ∧ y∈W ∧ active f r E i x y ∧ ∀ j∈C,active f r E j x y
abbrev Together (f : ℕ → Sample n) (r : ℕ → ℕ → ℕ) (E W : Finset ℕ) (i : Arm n)
    (C : Finset (Arm n)) := Relation.EqvGen (simultaneous f r E W i C)
def matchAll (f : ℕ → Sample n) (r : ℕ → ℕ → ℕ) (a d : ℕ) (i : Arm n)
    (C : Finset (Arm n)) (x y : ℕ) :=
  ∀ j∈C,∀ O T w,3*w≤d → Box (F f a) O T w i → Box (F f a) O T w j →
    potential f r a O T w i j x=potential f r a O T w i j y
def pool (f : ℕ → Sample n) (r : ℕ → ℕ → ℕ) (W : Finset ℕ) (a d : ℕ) (i : Arm n)
    (C : Finset (Arm n)) (x : ℕ) := W.filter (matchAll f r a d i C x)
theorem single (h : Together f r E W i C x y) (J : j∈C) : Reach f r E W i j x y := by
  induction h with
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih jh => exact .trans _ _ _ ih jh
  | rel _ _ h => exact .rel _ _ ⟨h.1,h.2.1,h.2.2.1,h.2.2.2 j J⟩
theorem allEq (g : ∀ z∈W, RowsAt f z E (r z))
    (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q))
    (R : Rules f r E W d) (A : a∈E)
    (h : Together f r E W i C x y) : matchAll f r a d i C x y :=
  fun _ J _ _ _ l b c => path g k R A l b c (single h J)
theorem restrictPath (g : ∀ z∈W, RowsAt f z E (r z))
    (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q))
    (R : Rules f r E W d) (A : a∈E)
    (h : Together f r E W i C x y) (e : matchAll f r a d i C z x) :
    Reach f r E (pool f r W a d i C z) i i x y := by
  have next {x y} (e : matchAll f r a d i C z x) (h : Together f r E W i C x y) :
      matchAll f r a d i C z y :=
    fun j J O T w l b c => (e j J O T w l b c).trans (allEq g k R A h j J O T w l b c)
  induction h with
  | refl => exact .refl _
  | symm _ _ t ih => exact .symm _ _ (ih (next e (.symm _ _ t)))
  | trans _ _ _ t _ ih jh => exact .trans _ _ _ (ih e) (jh (next e t))
  | rel x y h =>
    exact .rel _ _ ⟨mem_filter.mpr ⟨h.1,e⟩,mem_filter.mpr ⟨h.2.1,next e (.rel _ _ h)⟩,h.2.2.1,h.2.2.1⟩

def Nearby (P : Pair n) (i : Arm n) (C : Finset (Arm n)) (d : ℕ) :=
  ∀ j∈C,∃ O T w,3*w≤d ∧ Box P O T w i ∧ Box P O T w j

theorem extendPath (p : ∀ m∈E,real (F f m)) (g : ∀ z∈W, RowsAt f z E (r z))
    (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q))
    (A : a∈E) (b : Nearby (F f a) i C d)
    (h : Reach f r E (pool f r W a d i C z) i i x y) :
    Together f r E W i C x y := by
  induction h with
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih jh => exact .trans _ _ _ ih jh
  | rel x y h =>
    obtain ⟨X,e⟩ := mem_filter.mp h.1
    obtain ⟨Y,v⟩ := mem_filter.mp h.2.1
    refine .rel _ _ ⟨X,Y,h.2.2.1,?_⟩
    intro j J
    obtain ⟨O,T,w,l,s,t⟩ := b j J
    exact GuardLinkQuietFiber.transfer p g k A s t X Y
      ((e j J O T w l s t).symm.trans (v j J O T w l s t)) h.2.2.1

theorem interval (a0 : 2^128≤n) (p : ∀ m∈E,real (F f m)) (g : ∀ z∈W, RowsAt f z E (r z))
    (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q))
    (R : Rules f r E W d) (A : a∈E) (b : Nearby (F f a) i C d)
    (h : Together f r E W i C x y) (Z : z∈W) (M : m∈E)
    (L : less f r m i x z) (U : less f r m i z y) :
    Together f r E W i C x z ↔ ∀ j∈C,Reach f r E W i j x z := by
  refine ⟨fun q _ J => single q J,fun e => ?_⟩
  have t := restrictPath g k R A h (z:=x) (fun _ _ _ _ _ _ _ _ => rfl)
  have G : ∀ z∈pool f r W a d i C x, RowsAt f z E (r z) :=
    fun v V => g v (mem_filter.mp V).1
  have all : matchAll f r a d i C x z := fun _ J _ _ _ l s t => path g k R A l s t (e _ J)
  exact extendPath p g k A b (ForestQuietInterval.interval a0 p G (mem_filter.mpr ⟨Z,all⟩) M t L U)
#print axioms interval
end
end GuardLinkQuietMulti
