-- Lean 4.30.0-rc2. Every active chain gives global links on the entire rectangle.
import GuardLinkQuietUnion
namespace GuardLinkQuietActive
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardLinkJumpSafe GuardLinkJumpBatch GuardLinkJump GuardLinkJumpBox GuardLinkPoolPhase
open IslandPortRatioPalette IslandPortRatioRelay GuardDualSlope IslandPortRatioPoolWord
open Finset Classical StripTriStamp GuardLinkJumpNetwork GuardLinkJumpClosure GuardLinkJumpGlobal
open GuardLinkJumpChain GuardLinkQuietOrder GuardLinkJumpExtreme GuardLinkQuietGrid
noncomputable section
variable {n d N : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E W A B : Finset ℕ}
    {x y a : ℕ} {i j : Arm n}
def Hot (f : ℕ → Sample n) (r : ℕ → ℕ → ℕ) (E A B : Finset ℕ) (i : Arm n) :=
  ∃ x∈A,∃ y∈B,active f r E i x y
def adjacent (f : ℕ → Sample n) (r : ℕ → ℕ → ℕ) (E A B : Finset ℕ) (a d N : ℕ) (i j : Arm n) :=
  Hot f r E A B i ∧ Hot f r E A B j ∧
  ∃ O T w,3*w≤d ∧ T+w≤N ∧ Box (F f a) O T w i ∧ Box (F f a) O T w j
abbrev Chain (f : ℕ → Sample n) (r : ℕ → ℕ → ℕ) (E A B : Finset ℕ) (a d N : ℕ) :=
  Relation.TransGen (adjacent f r E A B a d N)
theorem every (p : ∀ m∈E,real (F f m)) (g : ∀ z∈W, RowsAt f z E (r z))
    (u : A⊆W) (v : B⊆W) (H : Grid f r E A B) (X : x∈A) (Y : y∈B)
    (e : Hot f r E A B i) : active f r E i x y := by
  obtain ⟨z,Z,t,T,m,M,q,Q,h⟩ := e
  refine ⟨m,M,q,Q,?_⟩
  by_contra b
  refine (ForestQuietTransfer.iffOrder p (g z (u Z)) (g t (v T)) M Q i.1 i.2).mpr ?_ h
  have w := (ForestQuietTransfer.iffOrder p (g x (u X)) (g y (v Y)) M Q i.1 i.2).mp b
  exact (H m M i z Z t T x X y Y).trans (w.trans (H q Q i x X y Y z Z t T))
theorem cross (p : ∀ m∈E,real (F f m)) (g : ∀ z∈W, RowsAt f z E (r z))
    (u : A⊆W) (v : B⊆W) (H : Grid f r E A B) (X : x∈A) (Y : y∈B)
    (e : Chain f r E A B a d N i j) : Linked f r E W a d N i j x y := by
  have one {i j} (h : adjacent f r E A B a d N i j) : Linked f r E W a d N i j x y := by
    obtain ⟨b,c,O,T,w,l,t,s,m⟩ := h
    exact .localBox l t s m (.rel _ _ ⟨u X,v Y,every p g u v H X Y b,every p g u v H X Y c⟩)
  induction e with
  | single h => exact one h
  | tail _ h ih => exact .arms ih (one h)
theorem entire (p : ∀ m∈E,real (F f m)) (g : ∀ z∈W, RowsAt f z E (r z))
    (u : A⊆W) (v : B⊆W) (H : Grid f r E A B) (hA : A.Nonempty) (Y : y∈B)
    (e : Chain f r E A B a d N i j) (X : x∈A ∪ B) : Linked f r E W a d N i j x y := by
  rcases mem_union.mp X with t|t
  · exact cross p g u v H t Y e
  obtain ⟨z,Z⟩ := hA
  exact .words (.rev (cross p g u v H Z t e)) (cross p g u v H Z Y e)
#print axioms entire
end
end GuardLinkQuietActive
