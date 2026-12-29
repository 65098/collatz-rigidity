import CutCollision
namespace CompetingBridge
open CrossScale Clock24 LandingLift CutCollision JointReturn

def x (t : Nat) := 33554432*t+345209
def y (t : Nat) := 33554432*t+345215
def u (t : Nat) := 8503056*t+87481
def v (t : Nat) := 9565938*t+98417
def M (n : Nat) := 11000000*n

theorem before (i b n t : Nat) (g : t≥n) (hi : i≤24)
    (e : (state i 33554432 b).1>11000000) (p : 0<n) :
    M n < run (33554432*t+b) i := by
  have d : 2^i ∣ 33554432 :=
    Nat.pow_dvd_pow 2 (show i≤25 by omega)
  have r := (affine i 33554432 b t d).1
  rw [r]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right e p)
    (Nat.le_trans (Nat.mul_le_mul_left _ g) (Nat.le_add_right _ _))

set_option maxRecDepth 4000 in
theorem cuts (n t : Nat) (p : 0<n) (a : n≤t) (b : 10*t≤11*n) :
    First (M n) (x t) 21 (u t) ∧ First (M n) (y t) 24 (v t) := by
  have i : (List.range 21).all (fun j => decide ((state j 33554432 345209).1>11000000)) =
     true := by decide +kernel
  have j : (List.range 24).all (fun k => decide ((state k 33554432 345215).1>11000000)) =
     true := by decide +kernel
  constructor
  · refine ⟨(spec 21 33554432 345209 8503056 87481 12 t (by decide) (by decide)).1,
      by unfold M u;omega,?_⟩
    intro s h
    exact before _ _ _ _ a (by omega)
      (of_decide_eq_true (List.all_eq_true.mp i s (List.mem_range.mpr h))) p
  · refine ⟨(spec 24 33554432 345215 9565938 98417 14 t (by decide) (by decide)).1,
      by unfold M v;omega,?_⟩
    intro s h
    exact before _ _ _ _ a (by omega)
      (of_decide_eq_true (List.all_eq_true.mp j s (List.mem_range.mpr h))) p

theorem bridge (n t : Nat) (p : 0<n) (a : n≤t) (b : 10*t≤11*n) :
    (∀ B≥M n, ¬ Same B (x t) (x t+6)) ∧
    run (x t) 24=run (x t+6) 24 ∧ run (u t) 3=v t ∧ M n < T (u t) := by
  have eq : x t+6=y t := by unfold x y;omega
  rw [eq]
  obtain ⟨l,r⟩ := cuts n t p a b
  have e : run (x t) 24=v t :=
    (spec 24 33554432 345209 9565938 98417 14 t (by decide) (by decide)).1
  refine ⟨?_,e.trans r.1.symm,?_,?_⟩
  · intro B h z
    have g := project h (show Hits (M n) (x t) (u t) from ⟨21,l⟩)
      (show Hits (M n) (y t) (v t) from ⟨24,r⟩) z
    unfold u v at g;omega
  · rw [← l.1,← shifted];exact e
  · unfold M T u;split <;> omega
#print axioms bridge
end CompetingBridge
