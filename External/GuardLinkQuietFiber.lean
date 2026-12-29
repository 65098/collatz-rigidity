-- Lean 4.30.0-rc2. On a level set of the integer potential the two orders coincide.
import GuardLinkQuietForced
import ForestQuietInterval
namespace GuardLinkQuietFiber
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardLinkJumpSafe GuardLinkJumpBatch GuardLinkJump GuardLinkJumpBox GuardLinkPoolPhase
open IslandPortRatioPalette IslandPortRatioRelay GuardDualSlope IslandPortRatioPoolWord
open Finset Classical StripTriStamp GuardLinkJumpNetwork GuardLinkJumpClosure GuardLinkJumpGlobal
open GuardLinkJumpChain GuardLinkQuietOrder GuardLinkJumpExtreme GuardLinkQuietGrid
noncomputable section
variable {n d w O T : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E W : Finset ℕ}
    {x y z a m : ℕ} {i j : Arm n}
def fiber (f : ℕ → Sample n) (r : ℕ → ℕ → ℕ) (W : Finset ℕ)
    (a O T w : ℕ) (i j : Arm n) (x : ℕ) :=
  W.filter fun y => potential f r a O T w i j x = potential f r a O T w i j y
theorem agree (g : ∀ z∈W, RowsAt f z E (r z))
    (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q))
    (A : a∈E) (M : m∈E) (p : real (F f m))
    (b : Box (F f a) O T w i) (c : Box (F f a) O T w j)
    (X : x∈W) (Y : y∈W)
    (e : potential f r a O T w i j x = potential f r a O T w i j y) :
    less f r m i x y ↔ less f r m j x y := by
  let S := fun m (v : Arm n) => slot (F f m) (r x m) (r y m) v.1 v.2
  have eq (v : Arm n) : S m v=S a v :=
    pinned (k m M a A) ((g x X).2 m M a A v.1 v.2) ((g y Y).2 m M a A v.1 v.2)
  let P := F f a
  have L : weight P O T w i*(S a j).Y=weight P O T w j*(S a i).Y := by
    change weight (F f a) O T w i*(V f r a j x-V f r a j y)=
      weight (F f a) O T w j*(V f r a i x-V f r a i y)
    unfold potential at e
    linarith only [e]
  refine Iff.trans (sign (i:=i) p M (g x X) (g y Y)) (Iff.trans ?_ (sign (i:=j) p M (g x X) (g y Y)).symm)
  change ((S m i).A*diff (F f m) (r x m) (r y m)<(S m i).M*(S m i).Y ↔
    (S m j).A*diff (F f m) (r x m) (r y m)<(S m j).M*(S m j).Y)
  rw [eq i,eq j]
  exact lock (same b c _ _) (factor c 0 0).1 (factor b 0 0).1 L _

theorem transfer (p : ∀ m∈E,real (F f m)) (g : ∀ z∈W, RowsAt f z E (r z))
    (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q))
    (A : a∈E) (b : Box (F f a) O T w i) (c : Box (F f a) O T w j)
    (X : x∈W) (Y : y∈W)
    (e : potential f r a O T w i j x = potential f r a O T w i j y)
    (h : active f r E i x y) : active f r E j x y := by
  obtain ⟨m,M,q,Q,H⟩ := h
  refine ⟨m,M,q,Q,?_⟩
  intro t
  have L := (ForestQuietTransfer.iffOrder p (g x X) (g y Y) M Q j.1 j.2).mp (fun n => n t)
  exact (ForestQuietTransfer.iffOrder p (g x X) (g y Y) M Q i.1 i.2).mpr
    ((agree g k A M (p m M) b c X Y e).trans (L.trans (agree g k A Q (p q Q) b c X Y e).symm)) H
#print axioms transfer
end
end GuardLinkQuietFiber
