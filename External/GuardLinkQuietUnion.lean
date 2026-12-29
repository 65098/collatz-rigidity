-- Lean 4.30.0-rc2. The witnessing word pair may change at every edge.
import GuardLinkQuietSelect
namespace GuardLinkQuietUnion
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardLinkJumpSafe GuardLinkJumpBatch GuardLinkJump GuardLinkJumpBox GuardLinkPoolPhase
open IslandPortRatioPalette IslandPortRatioRelay GuardDualSlope IslandPortRatioPoolWord
open Finset Classical StripTriStamp GuardLinkJumpNetwork GuardLinkJumpClosure GuardLinkJumpGlobal
open GuardLinkJumpChain GuardLinkQuietOrder GuardLinkJumpExtreme GuardLinkQuietGrid
noncomputable section
variable {n d : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E W A B : Finset ℕ}
    {x y a m q : ℕ} {i j : Arm n}
def Link (f : ℕ → Sample n) (r : ℕ → ℕ → ℕ) (E W A B : Finset ℕ) (d : ℕ) (i j : Arm n) :=
  ∃ a∈E,∃ N,∃ x∈A,∃ y∈B,Linked f r E W a d N i j x y
abbrev Joined (f : ℕ → Sample n) (r : ℕ → ℕ → ℕ) (E W A B : Finset ℕ) (d : ℕ) :=
  Relation.EqvGen (Link f r E W A B d)
theorem transfer (p : ∀ m∈E,real (F f m)) (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q))
    (g : ∀ z∈W, RowsAt f z E (r z)) (R : Rules f r E W d) (u : A⊆W) (v : B⊆W)
    (H : Grid f r E A B) (X : x∈A) (Y : y∈B) (M : m∈E)
    (e : Joined f r E W A B d i j) :
    less f r m i x y ↔ less f r m j x y := by
  induction e with
  | rel i j h =>
    obtain ⟨a,L,N,z,Z,t,T,q⟩ := h
    exact (H m M i x X y Y z Z t T).trans ((linked g k R L M (p m M) (u Z) (v T) q).trans
      (H m M j z Z t T x X y Y))
  | refl => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h t => exact h.trans t
theorem propagate (p : ∀ m∈E,real (F f m)) (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q))
    (g : ∀ z∈W, RowsAt f z E (r z)) (R : Rules f r E W d) (u : A⊆W) (v : B⊆W)
    (H : Grid f r E A B) (X : x∈A) (Y : y∈B) (M : m∈E) (Q : q∈E)
    (e : Joined f r E W A B d i j) (quiet : ¬jumps f r x y m q i.1 i.2) :
    ∀ z∈A,∀ t∈B,¬jumps f r z t m q j.1 j.2 := by
  intro z Z t T
  apply (ForestQuietTransfer.iffOrder p (g z (u Z)) (g t (v T)) M Q j.1 j.2).mpr
  have h := (ForestQuietTransfer.iffOrder p (g x (u X)) (g y (v Y)) M Q i.1 i.2).mp quiet
  have eq (l) (L : l∈E) := (transfer p k g R u v H X Y L e).trans (H l L j x X y Y z Z t T)
  exact (eq m M).symm.trans (h.trans (eq q Q))
#print axioms propagate
end
end GuardLinkQuietUnion
