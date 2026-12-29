-- Lean 4.19 / 4.30-rc2. Obstruction to exact three-point copying.
import FloorRoot
import DeepFork
namespace IslandCopyBarrier
open CrossScale Clock24 GateTest

theorem pure {u i : Nat} (p : odds u i=0) : u=2^i*run u i := by
  induction i with
  | zero => simp [run]
  | succ i ih =>
    rw [odds] at p
    have e : 2*T (run u i)=run u i := by unfold T;split <;> omega
    rw [run,Nat.pow_succ,Nat.mul_assoc,e]
    exact ih (by omega)

theorem zero {u i : Nat} (h : run u i%3=0) : odds u i=0 := by
  by_cases a : 0<odds u i
  · exact False.elim (FloorRoot.unitAfter a h)
  omega

theorem center {x y t : Nat} (c : run (2*y+1) t=2*x+1) (p : x%3=1) : y=x := by
  have e := pure (zero (u:=2*y+1) (i:=t) (by rw [c];omega))
  cases t with
  | zero => simp [run] at c;omega
  | succ t => rw [Nat.pow_succ',Nat.mul_assoc] at e;omega

theorem pair {u v i : Nat} (p : 0<i) (l : u≤v+1) (r : v≤u+1)
    (a : run u i%3=0) (b : 0<run u i)
    (c : run v i≤run u i+1) (n : u≠v) : False := by
  have e := pure (zero a)
  have d : 2≤2^i := Nat.pow_le_pow_right (by decide : 0<2) p
  have w : 0<odds v i := by
    by_cases j : odds v i=0
    · have f := pure j
      rcases Nat.lt_trichotomy (run u i) (run v i) with z|z|z
      · have g := Nat.mul_le_mul_left (2^i) z
        rw [Nat.mul_succ] at g;omega
      · rw [z] at e;omega
      have g := Nat.mul_le_mul_left (2^i) z
      rw [Nat.mul_succ] at g;omega
    omega
  have z := Nat.le_trans (Nat.mul_le_mul_right v
    (Nat.pow_le_pow_right (by decide : 0<3) w)) (OddCharge.ordered v i)
  unfold OddCharge.top at z
  have g := Nat.mul_le_mul_left (2^i) c
  rw [Nat.mul_succ] at g
  have q := Nat.mul_le_mul_left (2^i) (show 3≤run u i by omega)
  rw [Nat.mul_comm _ 3] at q
  omega

def Arms (x y i j : Nat) :=
  (run y i=x ∧ run (y+1) j=x+1) ∨ (run y i=x+1 ∧ run (y+1) j=x)

theorem single {x y i t : Nat} (l : 0<x) (a : Arms x y i i)
    (c : run (2*y+1) t=2*x+1) : y=x := by
  by_cases e : i=0
  · subst i;simp [Arms,run] at a;omega
  by_cases p : x%3=1
  · exact center c p
  exfalso
  by_cases h : run y i%3=0
  · exact pair (u:=y) (v:=y+1) (by omega) (by omega) (by omega) h
      (by unfold Arms at a;omega) (by unfold Arms at a;omega) (by omega)
  exact pair (u:=y+1) (v:=y) (i:=i) (by omega) (by omega) (by omega)
    (by unfold Arms at a;omega) (by unfold Arms at a;omega) (by unfold Arms at a;omega) (by omega)

theorem oddPower (n : Nat) : 3^n%2=1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ,Nat.mul_comm];omega

theorem compare {a b i j : Nat} (h : 3^a*2^j=3^b*2^i) : j≤i := by
  apply Classical.byContradiction
  intro w
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (show i+1≤j by omega)
  rw [e,Nat.add_assoc,Nat.pow_add,← Nat.mul_assoc,Nat.mul_right_comm] at h
  have u := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos i) h
  rw [Nat.add_comm 1,Nat.pow_succ,← Nat.mul_assoc] at u
  have := oddPower b
  omega

theorem clocks {y i j d : Nat} (p : 0<d)
    (h : run (y+2^(i+j)*d) i + run (y+1) j =
      run (y+1+2^(i+j)*d) j + run y i) : i=j := by
  have a := (DeepFork.shadow y (2^j*d) i).2
  have b := (DeepFork.shadow (y+1) (2^i*d) j).2
  rw [← Nat.mul_assoc,← Nat.pow_add] at a b
  rw [Nat.add_comm j i] at b
  rw [a,b,← Nat.mul_assoc _ (2^j),← Nat.mul_assoc _ (2^i)] at h
  have z := Nat.eq_of_mul_eq_mul_right p (show 3^odds y i*2^j*d=3^odds (y+1) j*2^i*d by omega)
  exact Nat.le_antisymm (compare z.symm) (compare z)

theorem two {x y i j t d : Nat} (l : 0<x) (a : Arms x y i j)
    (c : run (2*y+1) t=2*x+1) (p : 0<d)
    (h : run (y+2^(i+j)*d) i + run (y+1) j =
      run (y+1+2^(i+j)*d) j + run y i) : y=x := by
  have e := clocks p h
  subst j
  exact single l a c
#print axioms single
#print axioms two
end IslandCopyBarrier
