-- Lean 4.30.0-rc2. Two arms can change at unrelated pairs of tables.
import GuardLinkJumpChain
import ForestJumpDegree
namespace GuardLinkJumpNetwork
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardLinkJumpSafe GuardLinkJumpBatch GuardLinkJump GuardLinkJumpBox GuardLinkPoolPhase
open IslandPortRatioPalette IslandPortRatioRelay StripNearTest StripPoolAfter
open GuardDualSlope IslandPortRatioPoolWord Finset Classical StripTriStamp GuardLinkJumpChain
noncomputable section
variable {n d w O T : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E W : Finset ℕ}
    {x y a : ℕ} {i j : Arm n}
def active (f : ℕ → Sample n) (r : ℕ → ℕ → ℕ) (E : Finset ℕ) (i : Arm n) (x y : ℕ) :=
  ∃ m∈E,∃ q∈E,changeAt (F f m) (F f q) (r x m) (r y m) (r x q) (r y q) i.1 i.2
def edge (f : ℕ → Sample n) (r : ℕ → ℕ → ℕ) (E W : Finset ℕ) (i j : Arm n) (x y : ℕ) :=
  x∈W ∧ y∈W ∧ active f r E i x y ∧ active f r E j x y
abbrev Reach (f : ℕ → Sample n) (r : ℕ → ℕ → ℕ) (E W : Finset ℕ) (i j : Arm n) :=
  Relation.EqvGen (edge f r E W i j)
def V (f : ℕ → Sample n) (r : ℕ → ℕ → ℕ) (a : ℕ) (i : Arm n) (x : ℕ) :=
  (value (F f a) i.1 i.2 (r x a):ℤ)
def potential (f : ℕ → Sample n) (r : ℕ → ℕ → ℕ) (a O T w : ℕ) (i j : Arm n) (x : ℕ) :=
  weight (F f a) O T w i * V f r a j x - weight (F f a) O T w j * V f r a i x
def Rules (f : ℕ → Sample n) (r : ℕ → ℕ → ℕ) (E W : Finset ℕ) (d : ℕ) :=
  ∀ m∈E,∀ q∈E,∀ x∈W,∀ y∈W,
    rule (F f m) (F f q) (r x m) (r y m) (r x q) (r y q) d
theorem conserved (g : ∀ z∈W, RowsAt f z E (r z))
    (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q))
    (R : Rules f r E W d) (A : a∈E) (l : 3*w≤d)
    (b : Box (F f a) O T w i) (c : Box (F f a) O T w j)
    (e : edge f r E W i j x y) :
    potential f r a O T w i j x = potential f r a O T w i j y := by
  obtain ⟨X,Y,B,C⟩ := e
  let z := fun m => diff (F f m) (r x m) (r y m)
  let S := fun m (v : Arm n) => slot (F f m) (r x m) (r y m) v.1 v.2
  have eq (m) (M : m∈E) (v : Arm n) : S m v=S a v :=
    pinned (k m M a A) ((g x X).2 m M a A v.1 v.2) ((g y Y).2 m M a A v.1 v.2)
  obtain ⟨s,H,u⟩ := exists_min_image E z ⟨a,A⟩
  obtain ⟨t,G,v⟩ := exists_max_image E z ⟨a,A⟩
  have lift (p : Arm n) (h : active f r E p x y) :
      changeAt (F f s) (F f t) (r x s) (r y s) (r x t) (r y t) p.1 p.2 := by
    obtain ⟨m,M,q,Q,h0⟩ := h
    change proj (S m p) (z m)≠proj (S q p) (z q) at h0
    change proj (S s p) (z s)≠proj (S t p) (z t)
    rw [eq m M,eq q Q] at h0
    rw [eq s H,eq t G]
    exact inside (mono _) (u m M) (v m M) (u q Q) (v q Q) h0
  let U := weight (F f a) O T w j
  let L := weight (F f a) O T w i
  have r0 : ratio (S s i) (S s j) U L := by
    rw [eq s H,eq s H]; exact same b c _ _
  have lim : min U L ≤ (2:ℤ)^d*radix n := by
    have one : (1:ℤ) ≤ radix n := by exact_mod_cast (show 1≤radix n from Nat.two_pow_pos _)
    exact (min_le_left _ _).trans ((factor c 0 0).2.1.trans
      ((pow_le_pow_right₀ (by decide) l).trans (le_mul_of_one_le_right (by positivity) one)))
  have e0 : L*(S s j).Y=U*(S s i).Y :=
    (R s H t G x X y Y _ _ _ _ (lift i B) U L (factor c 0 0).1 (factor b 0 0).1 r0 lim).mp (lift j C)
  rw [eq s H,eq s H] at e0
  change L*(V f r a j x-V f r a j y)=U*(V f r a i x-V f r a i y) at e0
  unfold potential
  unfold L U at e0
  linarith only [e0]
theorem path (g : ∀ z∈W, RowsAt f z E (r z))
    (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q))
    (R : Rules f r E W d) (A : a∈E) (l : 3*w≤d)
    (b : Box (F f a) O T w i) (c : Box (F f a) O T w j)
    (e : Reach f r E W i j x y) :
    potential f r a O T w i j x = potential f r a O T w i j y := by
  induction e with
  | rel _ _ h => exact conserved g k R A l b c h
  | refl => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h t => exact h.trans t
#print axioms path
end
end GuardLinkJumpNetwork
