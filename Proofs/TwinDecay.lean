import MinCount
import TwinCapacity

namespace TwinDecay
open CrossScale Clock24 SharedShell MinCount TwinCapacity PrimitiveRoots OddCharge WordCover Classical

theorem tilt (a d r w v : Nat) (small : r ≤ d) (cap : 2*3^r ≤ 2^d) (order : v ≤ w) :
    w^r*v^(d-r)*shell (Pool a) d ≤ 2*(w^r*v^(d-r)*(2*d+1)+(w+v)^d) := by
  refine Nat.le_trans (Nat.mul_le_mul_left _ ?_) (two (2*T a) (2*T (T a)) d r w v small cap order)
  unfold shell tally
  apply HubVariance.mono
  intro i _
  by_cases p : Pool a (2^d+i)
  · have h : Values (2*T a) (2^d+i) ∨ Values (2*T (T a)) (2^d+i) := by
      rcases p with ⟨j,h,_⟩|⟨j,h,_⟩
      · exact .inl ⟨j,h⟩
      · exact .inr ⟨j,h⟩
    simp [bit,h]
    split <;> omega
  · simp [bit,p]

theorem decay (a d n t : Nat) (e : d = 5*n+1+t) :
    3456^n*2^(1+t)*shell (Pool a) d ≤
      2*3456^n*2^(1+t)*(2*d+1)+2*3125^n*2^(5*n)*5^(1+t) := by
  have cap : 2*3^(3*n) ≤ 2^d := by
    apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide : 0<2) (show 1+5*n ≤ d by omega))
    rw [Nat.pow_add, Nat.pow_mul, Nat.pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
  have h := tilt a d (3*n) 3 2 (by omega) cap (by decide)
  have scale : 2^(5*n)*(3^(3*n)*2^(d-3*n)) = 3456^n*2^(1+t) := by
    rw [show d-3*n = 2*n+(1+t) by omega, Nat.pow_add, Nat.pow_mul, Nat.pow_mul, Nat.pow_mul,
      show 3456=2^5*(3^3*2^2) by decide, Nat.mul_pow, Nat.mul_pow]
    ac_rfl
  have s := Nat.mul_le_mul_left (2^(5*n)) h
  rw [← Nat.mul_assoc, scale, Nat.mul_left_comm _ 2, Nat.mul_add, ← Nat.mul_assoc, scale,
    Nat.mul_add 2, show (3+2)^d = 3125^n*5^(1+t) by
      rw [show d=5*n+(1+t) by omega, Nat.pow_add, Nat.pow_mul]] at s
  exact Nat.le_trans s (Nat.le_of_eq (by ac_rfl))

theorem bound (a d n t : Nat) (e : d = 5*n+1+t) :
    3456^n*shell (Pool a) d ≤
      2*3456^n*(2*d+1)+2*3125^n*2^(5*n)*5^(1+t) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0<2^(1+t) from Nat.pow_pos (by decide))
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (2^(1+t)) (3456^n)]
  apply Nat.le_trans (decay a d n t e)
  exact Nat.add_le_add (Nat.le_of_eq (by ac_rfl)) (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))

end TwinDecay
