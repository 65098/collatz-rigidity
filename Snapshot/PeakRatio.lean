import Std
namespace PeakRatio

-- Number of length-n words whose multiplicative prefix maximum exceeds H.
def hits : Nat → Nat → Nat → Nat
  | 0,x,H => if H<x then 1 else 0
  | n+1,x,H => if H<x then 2^(n+1) else
      hits n x (2*H) + hits n (3*x) (2*H)

theorem stop (x H n : Nat) (g : H<x) : hits n x H=2^n := by
  cases n <;> simp [hits,g]

theorem bound (n x H : Nat) : H*hits n x H ≤ 2^n*x := by
  induction n generalizing x H with
  | zero => simp only [hits];split <;> simp <;> omega
  | succ n ih =>
    by_cases a : H<x
    · rw [stop _ _ _ a,Nat.mul_comm H];exact Nat.mul_le_mul_left _ (by omega)
    rw [hits,if_neg a,Nat.mul_add,Nat.pow_succ,Nat.mul_comm (2^n) 2,Nat.mul_assoc]
    have p := ih x (2*H)
    have q := ih (3*x) (2*H)
    rw [Nat.mul_assoc] at p
    rw [Nat.mul_assoc,Nat.mul_left_comm (2^n) 3] at q
    omega

theorem halve (n x H : Nat) (p : 0<H) (a : 2*x≤3*H) :
    4*hits n x (2*H) ≤ 3*hits n x H := by
  induction n generalizing x H with
  | zero => simp only [hits];split <;> split <;> omega
  | succ n ih =>
    by_cases e : H<x
    · rw [stop _ _ _ e]
      have b := bound (n+1) x (2*H)
      have c := Nat.mul_le_mul_left (2^(n+1)) a
      rw [Nat.mul_left_comm (2^(n+1)) 2,Nat.mul_left_comm (2^(n+1)) 3,
          Nat.mul_comm (2^(n+1)) H] at c
      rw [Nat.mul_assoc] at b
      apply Nat.le_of_mul_le_mul_left _ p
      rw [Nat.mul_left_comm H 4,Nat.mul_left_comm H 3]
      omega
    rw [hits,hits,if_neg (by omega : ¬ 2*H<x),if_neg e]
    have i := ih x (2*H) (by omega) (by omega)
    have j := ih (3*x) (2*H) (by omega) (by omega)
    omega

-- A lower estimate uses the mass of slopes still below the threshold.
def leftMass : Nat → Nat → Nat → Nat
  | 0,x,H => if H<x then 0 else x
  | n+1,x,H => if H<x then 0 else
      leftMass n x (2*H)+leftMass n (3*x) (2*H)

theorem converse (n x H : Nat) (a : 2*x≤3*H) :
    2*(4^n*x) ≤ 3*H*(2^n*hits n x H)+2*leftMass n x H := by
  induction n generalizing x H with
  | zero => simp only [hits,leftMass];split <;> simp <;> omega
  | succ n ih =>
    by_cases e : H<x
    · rw [stop _ _ _ e,leftMass,if_pos e,← Nat.mul_pow,show 2*2=4 by decide,
        Nat.mul_comm (3*H),Nat.mul_left_comm 2]
      have := Nat.mul_le_mul_left (4^(n+1)) a
      omega
    have u := ih x (2*H) (by omega)
    have v := ih (3*x) (2*H) (by omega)
    rw [Nat.mul_left_comm (4^n) 3] at v
    rw [hits,leftMass,if_neg e,if_neg e,Nat.pow_succ,Nat.pow_succ 2,Nat.mul_comm (4^n) 4,
      Nat.mul_assoc 4,Nat.mul_comm (2^n) 2,Nat.mul_add (2*2^n),Nat.mul_add (3*H)]
    have f (w : Nat) : 3*H*(2*2^n*w)=3*(2*H)*(2^n*w) := by ac_rfl
    rw [f,f]
    omega

theorem double (n x H : Nat) (_p : 0<H) (a : x≤H) :
    H*(2^n*hits n x H) ≤ 3*H*(2^n*hits n x (2*H)) + leftMass n x (2*H) := by
  have v := converse n x (2*H) (by omega)
  have w := Nat.mul_le_mul_left (2^n) (bound n x H)
  rw [Nat.mul_left_comm (2^n) H,← Nat.mul_assoc (2^n) (2^n),← Nat.mul_pow] at w
  rw [show 2*2=4 by decide] at w
  rw [show 3*(2*H)*(2^n*hits n x (2*H))=2*(3*H*(2^n*hits n x (2*H))) by ac_rfl] at v
  omega
#print axioms halve
#print axioms double
end PeakRatio

namespace PeakRatio
theorem square (a b : Nat) :
    12*((a+b)*(a+b)) ≤ 33*(a*a)+19*(b*b) := by
  have h (x y : Nat) : 2*(x*y)≤x*x+y*y := by
    by_cases p : y≤x
    · have w := Nat.mul_le_mul_right (x-y) p
      rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm y x] at w
      have r := Nat.mul_le_mul_left x p
      have s := Nat.mul_le_mul_right y p
      omega
    have q : x≤y := by omega
    have w := Nat.mul_le_mul_right (y-x) q
    rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_comm y x] at w
    have r := Nat.mul_le_mul_left x q
    have s := Nat.mul_le_mul_right y q
    omega
  have g := h (12*a) (7*b)
  rw [Nat.mul_mul_mul_comm 12 a 7, Nat.mul_mul_mul_comm 12 a 12,Nat.mul_mul_mul_comm 7 b 7] at g
  rw [Nat.add_mul,Nat.mul_add a,Nat.mul_add b,Nat.mul_comm b a]
  omega

theorem decay (n x H : Nat) :
    leftMass n x H * leftMass n x H ≤ 15^n*(x*H) := by
  induction n generalizing x H with
  | zero =>
    simp only [leftMass,Nat.pow_zero,Nat.one_mul]
    split
    · simp
    exact Nat.mul_le_mul_left _ (by omega)
  | succ n ih =>
    rw [leftMass]
    split
    · simp
    have g := ih x (2*H)
    have h := ih (3*x) (2*H)
    rw [show 15^n*(x*(2*H))=2*(15^n*(x*H)) by ac_rfl] at g
    rw [show 15^n*(3*x*(2*H))=6*(15^n*(x*H)) by rw [show 6=3*2 by decide];ac_rfl] at h
    have v := square (leftMass n x (2*H)) (leftMass n (3*x) (2*H))
    rw [Nat.pow_succ,Nat.mul_comm (15^n),Nat.mul_assoc 15]
    omega

-- If observed misses differ from floor + transient count by at most E,
-- the finite-height estimates inherit only an additive error.
theorem transfer (m n floor a b e : Nat)
    (hi : 4*b ≤ 3*a) (lo : a ≤ 3*b+e)
    (u : m≤floor+a+e) (v : floor+a≤m+e)
    (s : n≤floor+b+e) (t : floor+b≤n+e) :
    4*n ≤ 3*m+floor+7*e ∧ m+2*floor≤3*n+5*e := by omega

#print axioms decay
#print axioms transfer
end PeakRatio
