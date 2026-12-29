-- Lean 4.19 / 4.30-rc2. All one-ascent sources and the previous half/third variants.
import GuardTreeTest
namespace GuardSegment
open CrossScale Clock24 GuardSwitch

-- c=0: pure climb then descent. c=1: insert the even-odd shortcut.
def Clear (a b : Nat) := ∀ j k c q, c≤1 → 2*c≤j →
    2^j*b+1=3^(k+c)*q → (2^k*q-1)%3≠0 → a<2^k*q

def chain (a x : Nat) : Nat → Bool
  | 0 => decide (a<x ∨ (x-1)%3=0)
  | k+1 => decide (a<x ∨ (x-1)%3=0) &&
    (if x%3=0 then chain a (2*(x/3)) k else true)

theorem sound {a x n : Nat} (h : chain a x n=true) (k q : Nat) (l : k≤n)
    (f : x=3^k*q) (u : (2^k*q-1)%3≠0) : a<2^k*q := by
  induction n generalizing k x q with
  | zero =>
    rw [show k=0 by omega] at *
    simp [chain] at h
    simp at f u ⊢;omega
  | succ n ih =>
    rw [chain,Bool.and_eq_true,decide_eq_true_eq] at h
    cases k with
    | zero => simp at f u ⊢;omega
    | succ k =>
      rw [Nat.pow_succ',Nat.mul_assoc] at f
      rw [Nat.pow_succ,Nat.mul_assoc] at u ⊢
      have w := h.2
      rw [if_pos (by omega : x%3=0)] at w
      exact ih w k (2*q) (by omega) (by rw [Nat.mul_left_comm (3^k) 2];omega) u

def atJ (a b n j : Nat) :=
  let x := 2^j*b+1
  chain a x n && (if 2≤j ∧ x%3=0 then chain a (x/3) n else true)

def row (a b n : Nat) :=
  decide (a≤b) && (List.range (n+2)).all (atJ a b n)

theorem complete {a b n : Nat} (v : a<2^(n+1)) (h : row a b n=true) : Clear a b := by
  unfold row at h
  rw [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  intro j k c q w t e u
  apply Nat.lt_of_not_ge
  intro l
  have p : 0<q := by
    by_cases z : q=0
    · rw [z,Nat.mul_zero] at e;omega
    omega
  have g := Nat.le_mul_of_pos_right (2^k) p
  have d : k≤n := Nat.le_of_not_gt fun z => by
    have := Nat.pow_le_pow_right (by decide : 0<2) z;omega
  have y : j<n+2 := by
    apply Nat.lt_of_not_ge
    intro s
    have r : 3^(k+c)≤2^j*2^k := by
      rw [← Nat.pow_add]
      apply Nat.le_trans (Nat.pow_le_pow_left (by decide : 3≤2^2) (k+c))
      rw [← Nat.pow_mul];exact Nat.pow_le_pow_right (by decide) (by omega)
    have m := Nat.mul_le_mul_right q r
    rw [Nat.mul_assoc,← e] at m
    have := Nat.mul_le_mul_left (2^j) (Nat.le_trans l h.1)
    omega
  have r := h.2 j (List.mem_range.mpr y)
  unfold atJ at r
  simp only [Bool.and_eq_true] at r
  by_cases z : c=0
  · rw [z,Nat.add_zero] at e
    exact Nat.not_lt_of_ge l (sound r.1 _ _ d e u)
  rw [show c=1 by omega,Nat.pow_succ',Nat.mul_assoc] at e
  have b0 := r.2
  rw [if_pos (by omega : 2≤j ∧ (2^j*b+1)%3=0)] at b0
  exact Nat.not_lt_of_ge l (sound b0 k q d (by omega) u)

def screen (a n t : Nat) :=
  (List.range (t+1)).all (fun r => row a (run a r) n)

theorem screened {a n t : Nat} (v : a<2^(n+1)) (h : screen a n t=true) :
    ∀ r≤t, Clear a (run a r) := by
  unfold screen at h
  rw [List.all_eq_true] at h
  exact fun r l => complete v (h r (List.mem_range.mpr (by omega)))

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem small : ∀ t≤9, Clear 25727 (run 25727 t) :=
  screened (n:=14) (by decide) (by decide +kernel)
#print axioms complete
#print axioms small
end GuardSegment
