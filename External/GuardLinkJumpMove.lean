-- Lean 4.30.0-rc2. Opposite blockers require very large relative slope coefficients.
import GuardLinkJumpBatch
namespace GuardLinkJumpMove
open GuardLinkJump GuardLinkJumpSafe GuardLinkPoolPhase GuardLinkWordTight
open ForestPoolPairs IslandPortRatioPoolWord IslandPortRatioPoolMatch IslandPortRatioPalette
open IslandPortRatioRelay GuardDualTable
def project (s : Slot) (x : ℤ) := s.A*x/s.M
theorem crossing {s : Slot} {x z : ℤ} (h : z ≤ x) (e : project s x ≠ project s z) :
    up {s with Y := project s x} x z := by
  have p : s.A*z≤s.A*x := mul_le_mul_of_nonneg_left h s.ha.le
  have q : project s z < project s x := lt_of_le_of_ne (Int.ediv_le_ediv s.hm p) (Ne.symm e)
  exact ⟨(Int.ediv_lt_iff_lt_mul s.hm).mp q |>.trans_eq (mul_comm _ _),(mul_comm _ _).trans_le ((Int.le_ediv_iff_mul_le s.hm).mp le_rfl)⟩
theorem blockers {s t : Slot} {x u v D L : ℤ}
    (r : ratio s t u v) (a : 0<u) (b : 0<v) (d : 0<D) (l : 0<L)
    (p : D*(s.A*(2*L)) < s.M) (q : D*(t.A*(2*L)) < t.M)
    (h : project s (x+L) ≠ project s x) (g : project t x ≠ project t (x-L)) :
    D < min u v := by
  let S := {s with Y := project s (x+L)}
  let T := {t with Y := project t x}
  have H : up S (x+L) x := crossing (by omega) h
  have G : up T x (x-L) := crossing (by omega) g
  have I : GuardLinkJump.jump S (x+L) (x-L) :=
    Or.inl ⟨lt_trans (mul_lt_mul_of_pos_left (by omega) S.ha) H.1,H.2⟩
  have J : GuardLinkJump.jump T (x+L) (x-L) :=
    Or.inl ⟨G.1, G.2.trans (mul_le_mul_of_nonneg_left (by omega) T.ha.le)⟩
  have M (w : Slot) (c : D*(w.A*(2*L)) < w.M) : tight w (x+L) (x-L) D 1 := by
    refine ⟨?_,one_dvd _⟩
    rw [show x+L-(x-L)=2*L by ring,abs_of_pos (mul_pos w.ha (by omega))]
    exact c
  by_contra! z
  have R : ratio S T u v := r
  have eq := (sync I R a b d (M S p) (M T q) (by simpa using z)).mp J
  have w := (transport H R a).1
  rw [←eq] at w
  linarith only [w,mul_le_mul_of_nonneg_left G.2 b.le]

theorem move {ι : Type} (F : ι → Slot) (x : ℤ) {D L : ℤ} (d : 0<D) (l : 0<L)
    (p : ∀ i,D*((F i).A*(2*L)) < (F i).M)
    (k : ∀ i j,∃ u v,0<u ∧ 0<v ∧ ratio (F i) (F j) u v ∧ min u v≤D) :
    (∀ i, project (F i) (x+L)=project (F i) x) ∨
    (∀ i, project (F i) (x-L)=project (F i) x) := by
  by_contra! e
  obtain ⟨i,a⟩ := e.1
  obtain ⟨j,b⟩ := e.2
  obtain ⟨u,v,U,V,r,w⟩ := k i j
  exact w.not_gt (blockers r U V d l (p i) (p j) a (Ne.symm b))
#print axioms move
end GuardLinkJumpMove
