-- Lean 4.30.0-rc2. Signed jump thresholds, including equality at the upper endpoint.
import GuardLinkPoolPhase
namespace GuardLinkJump
structure Slot where
  A : ℤ
  M : ℤ
  Y : ℤ
  ha : 0 < A
  hm : 0 < M

def up (s : Slot) (x z : ℤ) := s.A*z < s.M*s.Y ∧ s.M*s.Y ≤ s.A*x
def jump (s : Slot) (x z : ℤ) := up s x z ∨ up s z x
def ratio (s t : Slot) (u v : ℤ) := v*t.A*s.M = u*s.A*t.M
def tight (s : Slot) (x z D R : ℤ) := D*|s.A*(x-z)| < s.M ∧ R ∣ s.Y
variable {s t : Slot} {x z u v D R : ℤ}
theorem transport (h : up s x z) (r : ratio s t u v) (a : 0<u) :
    v*t.A*z < t.M*(u*s.Y) ∧ t.M*(u*s.Y) ≤ v*t.A*x := by
  unfold ratio at r
  constructor
  · apply lt_of_mul_lt_mul_left _ s.hm.le
    linarith only [mul_lt_mul_of_pos_left h.1 (mul_pos a t.hm), congrArg (fun w => w*z) r]
  apply le_of_mul_le_mul_left _ s.hm
  linarith only [mul_le_mul_of_nonneg_left h.2 (mul_pos a t.hm).le, congrArg (fun w => w*x) r]

theorem transfer (h : jump s x z) (r : ratio s t u v) (a : 0<u) (b : 0<v)
    (e : v*t.Y=u*s.Y) : jump t x z := by
  have aux {i j} (q : up s i j) : up t i j := by
    have g := transport q r a
    rw [←e] at g
    constructor
    · apply lt_of_mul_lt_mul_left _ b.le
      linarith only [g.1]
    apply le_of_mul_le_mul_left _ b
    linarith only [g.2]
  exact h.imp aux aux

theorem bound (h : up s x z) (g : up t x z) (r : ratio s t u v) (a : 0<u) (b : 0<v)
    (d : 0<D) (c : D*|t.A*(x-z)| < t.M) : D*|v*t.Y-u*s.Y| < v := by
  have f := transport h r a
  have l : |t.M*(v*t.Y-u*s.Y)| < v*(t.A*(x-z)) := by
    rw [abs_lt]
    constructor
    · linarith only [f.2,mul_lt_mul_of_pos_left g.1 b]
    linarith only [f.1,mul_le_mul_of_nonneg_left g.2 b.le]
  rw [abs_mul,abs_of_pos t.hm] at l
  apply lt_of_mul_lt_mul_left _ t.hm.le
  have w := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_abs_self _) d.le) c
  linarith only [mul_lt_mul_of_pos_left l d,mul_lt_mul_of_pos_left w b]

theorem cost (h : jump s x z) (g : jump t x z) (r : ratio s t u v) (a : 0<u) (b : 0<v)
    (d : 0<D) (p : tight s x z D R) (q : tight t x z D R)
    (e : v*t.Y≠u*s.Y) : D*R < v := by
  have ord {w i j} (l : up w i j) : j < i :=
    lt_of_mul_lt_mul_left (l.1.trans_le l.2) w.ha.le
  have l : D*|v*t.Y-u*s.Y| < v := by
    rcases h with h|h <;> rcases g with g|g
    · exact bound h g r a b d q.1
    · exact False.elim ((ord h).not_ge (ord g).le)
    · exact False.elim ((ord h).not_ge (ord g).le)
    apply bound h g r a b d
    rw [abs_mul,abs_sub_comm,←abs_mul]
    exact q.1
  have dv : R ∣ v*t.Y-u*s.Y := dvd_sub (dvd_mul_of_dvd_right q.2 _) (dvd_mul_of_dvd_right p.2 _)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr e)) (by rcases abs_choice (v*t.Y-u*s.Y) with f|f <;> rw [f] <;> first | exact dv | exact dvd_neg.mpr dv)) d.le) l

theorem sync (h : jump s x z) (r : ratio s t u v) (a : 0<u) (b : 0<v)
    (d : 0<D) (p : tight s x z D R) (q : tight t x z D R)
    (l : min u v ≤ D*R) : jump t x z ↔ v*t.Y=u*s.Y := by
  refine ⟨fun g => ?_, transfer h r a b⟩
  by_contra e
  exact l.not_gt (lt_min (cost g h (show ratio t s v u from Eq.symm r) b a d q p (Ne.symm e))
    (cost h g r a b d p q e))
#print axioms sync
end GuardLinkJump
