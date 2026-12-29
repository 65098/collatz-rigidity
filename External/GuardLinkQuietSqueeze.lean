-- Lean 4.30.0-rc2. The hot arm brackets a threshold. No clock or precision budget.
import GuardLinkQuietInterval
import ForestQuietSplit
namespace GuardLinkQuietSqueeze
open IslandPortRatioPalette
open GuardLinkJump GuardLinkJumpSafe GuardLinkPoolPhase GuardLinkJumpNetwork
open GuardLinkJumpBox ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardLinkQuietOrder GuardLinkJumpChain GuardLinkJumpExtreme
noncomputable section
variable {s t : Slot} {u v x y : ℤ}
def fits (s : Slot) (x : ℤ) := s.M*(s.Y-1)<s.A*x ∧ s.A*x<s.M*(s.Y+1)
theorem squeeze (r : ratio s t u v) (a : 0<u) (b : 0<v)
    (l : s.A*x<s.M*s.Y) (h : s.M*s.Y≤s.A*y) (p : fits t x) (q : fits t y) :
    |v*t.Y-u*s.Y| < v := by
  obtain ⟨L,U⟩ := transport (show up s y x from ⟨l,h⟩) r a
  rw [abs_lt]
  constructor
  · apply lt_of_mul_lt_mul_left _ t.hm.le
    linarith only [U,mul_lt_mul_of_pos_left q.2 b]
  apply lt_of_mul_lt_mul_left _ t.hm.le
  linarith only [L,mul_lt_mul_of_pos_left p.1 b]

variable {n : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E : Finset ℕ} {a m X Y : ℕ}
    {i j : Arm n}
def data (f : ℕ → Sample n) (r : ℕ → ℕ → ℕ) (X Y a : ℕ) (i : Arm n) :=
  slot (F f a) (r X a) (r Y a) i.1 i.2
theorem fit (p : real (F f m)) (M : m∈E) (g : RowsAt f X E (r X)) (h : RowsAt f Y E (r Y)) :
    fits (data f r X Y m i) (gapAt f r X Y m) := by
  let P := F f m
  have e := GuardLinkPoolPhase.identity p (g.1 m M).1 (h.1 m M).1 i.1 i.2
  have t (z) : rem0 P i.1 i.2 z < GuardLinkPoolPhase.m P i.1 i.2 :=
    Nat.mod_lt _ (pos P i.1 i.2)
  have x0 := t (r X m)
  have y0 := t (r Y m)
  unfold P at x0 y0
  unfold disp at e
  simp only [fits,data,slot,gapAt,diff]
  constructor <;> linarith

theorem all (p : ∀ m∈E,real (F f m)) (g : RowsAt f X E (r X)) (h : RowsAt f Y E (r Y))
    (k : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q)) (A : a∈E)
    (H : active f r E i X Y)
    (R : ratio (data f r X Y a i) (data f r X Y a j) u v) (U : 0<u) (B : 0<v) :
    |v*(data f r X Y a j).Y-u*(data f r X Y a i).Y| < v := by
  have eq (m) (M : m∈E) (z : Arm n) : data f r X Y m z=data f r X Y a z :=
    pinned (k m M a A) (g.2 m M a A z.1 z.2) (h.2 m M a A z.1 z.2)
  have sig (m) (M : m∈E) :
      less f r m i X Y ↔ (data f r X Y a i).A * gapAt f r X Y m <
        (data f r X Y a i).M*(data f r X Y a i).Y := by
    rw [←eq m M]; exact sign (p m M) M g h
  have good (m) (M : m∈E) : fits (data f r X Y a j) (gapAt f r X Y m) := by
    rw [←eq m M];exact fit (p m M) M g h
  obtain ⟨m,M,q,Q,H0⟩ := H
  have ne : ¬(less f r m i X Y ↔ less f r q i X Y) :=
    fun t => (ForestQuietTransfer.iffOrder p g h M Q i.1 i.2).mpr t H0
  rw [sig m M,sig q Q] at ne
  by_cases b : (data f r X Y a i).A * gapAt f r X Y m <
      (data f r X Y a i).M*(data f r X Y a i).Y
  · exact squeeze R U B b (le_of_not_gt (fun e => ne (iff_of_true b e))) (good m M) (good q Q)
  exact squeeze R U B (Classical.byContradiction fun t => ne (iff_of_false b t)) (le_of_not_gt b) (good q Q) (good m M)
#print axioms all
end
end GuardLinkQuietSqueeze
