-- Lean 4.30.0-rc2. Directed propagation with no Joint or Grid hypothesis.
import GuardLinkQuietRange
namespace GuardLinkQuietSpread
open GuardLinkQuietCold
open GuardLinkJump GuardLinkJumpSafe GuardLinkPoolPhase GuardLinkJumpNetwork
open GuardLinkJumpBox ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardLinkQuietOrder GuardLinkJumpChain GuardLinkJumpExtreme GuardLinkQuietSqueeze
open IslandPortRatioPalette IslandPortRatioPoolWord GuardLinkQuietDen GuardLinkQuietGrid
open GuardLinkQuietActive Finset Classical StripTriStamp
noncomputable section
variable {n : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E W A B : Finset ℕ} {a m X Y : ℕ}
    {i j : Arm n}
def flow (P : Pair n) := Relation.ReflTransGen (fun i j : Arm n => den P i j ≤ radix n)
theorem one (p : ∀ m∈E,real (F f m)) (g : RowsAt f X E (r X)) (h : RowsAt f Y E (r Y))
    (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q)) (A : a∈E)
    (H : active f r E i X Y) (l : den (F f a) i j ≤ radix n) :
    L f r a i j X=L f r a i j Y := by
  by_contra ne
  exact (small p g h k A H j).not_ge (l.trans (ForestJumpSize.price
    (by exact_mod_cast (show 0<radix n from Nat.two_pow_pos _)) (sub_ne_zero.mpr ne)
    (GuardLinkQuietDen.dvd (p a A) g h A)))
theorem along (p : ∀ m∈E,real (F f m)) (g : RowsAt f X E (r X)) (h : RowsAt f Y E (r Y))
    (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q)) (A : a∈E)
    (H : active f r E i X Y) (l : flow (F f a) i j) :
    active f r E j X Y ∧ ∀ m∈E, (less f r m i X Y ↔ less f r m j X Y) := by
  induction l with
  | refl => exact ⟨H,fun _ _ => Iff.rfl⟩
  | @tail u v _ t ih =>
    refine ⟨spread p g h k A ih.1 t,?_⟩
    intro m M
    refine (ih.2 m M).trans ?_
    have e := one p g h k A ih.1 (j:=v) t
    have d := delta (f:=f) (r:=r) (a:=a) (i:=u) (j:=v) (X:=X) (Y:=Y)
    rw [e,sub_self] at d
    have eq (z : Arm n) : data f r X Y m z=data f r X Y a z :=
      pinned (k m M a A) (g.2 m M a A z.1 z.2) (h.2 m M a A z.1 z.2)
    refine Iff.trans (sign (i:=u) (p m M) M g h) (Iff.trans ?_ (sign (i:=v) (p m M) M g h).symm)
    let z := gapAt f r X Y m
    let S := data f r X Y
    change ((S m u).A*z<(S m u).M*(S m u).Y ↔ (S m v).A*z<(S m v).M*(S m v).Y)
    unfold S
    rw [eq u,eq v]
    exact lock (rat _ _ _ _ _) (positive _ _ _) (positive _ _ _) (sub_eq_zero.mp d.symm) z

theorem mixed (p : ∀ m∈E,real (F f m)) (g : ∀ z∈W, RowsAt f z E (r z))
    (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q)) (A : a∈E)
    (l : flow (F f a) i j) : Reach f r E W i j X Y ↔ Reach f r E W i i X Y := by
  constructor
  · intro e
    induction e with
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih jh => exact .trans _ _ _ ih jh
    | rel _ _ h => exact .rel _ _ ⟨h.1,h.2.1,h.2.2.1,h.2.2.1⟩
  intro e
  induction e with
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih jh => exact .trans _ _ _ ih jh
  | rel _ _ h =>
    exact .rel _ _ ⟨h.1,h.2.1,h.2.2.1,(along p (g _ h.1) (g _ h.2.1) k A h.2.2.1 l).1⟩
#print axioms mixed
end
end GuardLinkQuietSpread
