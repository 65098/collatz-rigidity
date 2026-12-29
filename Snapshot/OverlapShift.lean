import Std

namespace OverlapShift

-- tri n = 0 + ... + n, area n = sum over phases r of r*(n-r).
def tri : Nat → Nat
  | 0 => 0
  | n+1 => tri n + (n+1)

def area : Nat → Nat
  | 0 => 0
  | n+1 => area n + tri n

theorem twice_tri (n : Nat) : 2*tri n = n*n+n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tri, Nat.mul_add, ih]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

theorem six_area (n : Nat) : 6*area n + n = n*n*n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [area, Nat.mul_add, show 6 * tri n = 3*(2*tri n) by omega, twice_tri]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

theorem phase_bound {a b : Nat} (hb : 3 ≤ b) (ha : a < 3*b) :
    a*b*b ≤ 18*area b := by
  have t := Nat.mul_le_mul_right (b*b) (show a+1 ≤ 3*b by omega)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc 3, ← Nat.mul_assoc b b b,
    ← six_area] at t
  have u := Nat.mul_le_mul_right b hb
  rw [Nat.mul_assoc a]
  omega

def step (n : Nat) := if n % 2 = 0 then n/2 else (3*n+1)/2
def run : Nat → Nat → Nat
  | 0,n => n
  | k+1,n => run k (step n)
def cnt : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,n => (if n%2 = 0 then 0 else 1) + cnt k (step n)

theorem shift (k n d : Nat) :
    run k (n+2^k*d) = run k n + 3^(cnt k n)*d := by
  induction k generalizing n d with
  | zero => simp [run,cnt]
  | succ k ih =>
    let c := if n%2 = 0 then 0 else 1
    have t : step (n+2^(k+1)*d) = step n + 2^k*(3^c*d) := by
      rw [Nat.pow_succ, Nat.mul_right_comm (2^k) 2 d]
      by_cases h : n%2=0
      · simp [c, h, step] <;> omega
      · simp [c, h, step, ← Nat.mul_assoc, Nat.mul_right_comm (2^k) 3 d] <;> omega
    rw [run, t, ih, run, cnt, Nat.pow_add]
    change _ = _ + 3^c * _ * d
    ac_rfl

#print axioms phase_bound
#print axioms shift
end OverlapShift
