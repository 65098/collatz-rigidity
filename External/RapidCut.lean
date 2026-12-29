import TimedCriterion
import LandingDeviation
namespace RapidCut
open PortResidualMask CrossScale Clock24 GuardClockTail IslandPortRatioFutureTail
open IslandPortRatioRelayFiber
noncomputable section
variable {n b z : ℕ}

def scale (n : ℕ) := (level n).log2+1
def bottom (n : ℕ) := 1200+21*scale n
def pivot (n : ℕ) := 5000000*scale n
def charge (n b : ℕ) := 484*b+100000*min b (pivot n)
def next (n b : ℕ) := if pivot n ≤ b then 7933*b/10000 else 999*b/1000

theorem logBound (n : ℕ) : Real.log (level n) ≤ 694/1000*(scale n:ℝ) := by
  have t : 0<level n := by unfold level fee steps;positivity
  have u : level n ≤ 2^scale n := Nat.lt_log2_self.le
  have m := Real.log_le_log (by positivity : (0:ℝ)<level n)
    (show (level n:ℝ)≤(2:ℝ)^scale n by exact_mod_cast u)
  rw [Real.log_pow,mul_comm] at m
  exact m.trans (mul_le_mul_of_nonneg_right (by linarith [Real.log_two_lt_d9]) (by positivity))

theorem rate (r : clean n b z) (q : bottom n ≤ b) :
    1000*odds z b ≤ 629*b ∧ (pivot n ≤ b → 10000*odds z b ≤ 5003*b) := by
  have m := logBound n
  have u := (le_abs_self (dev z b)).trans (r b le_rfl)
  unfold dev at u
  constructor
  · have e : 21*(scale n:ℝ) ≤ b := by
      exact_mod_cast (show 21*scale n ≤ b by unfold bottom at q;omega)
    have g : radius b (level n) ≤ 258/1000*(b:ℝ) := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      linarith only [mul_le_mul_of_nonneg_left m (Nat.cast_nonneg (α:=ℝ) b),
        mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) b),sq_nonneg (b:ℝ)]
    exact_mod_cast (show 1000*(odds z b:ℝ) ≤ 629*b by linarith only [u,g])
  · intro h
    have e : 5000000*(scale n:ℝ) ≤ b := by exact_mod_cast (show 5000000*scale n ≤ b from h)
    have g : radius b (level n) ≤ 6/10000*(b:ℝ) := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      linarith only [mul_le_mul_of_nonneg_left m (Nat.cast_nonneg (α:=ℝ) b),
        mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) b),sq_nonneg (b:ℝ)]
    exact_mod_cast (show 10000*(odds z b:ℝ) ≤ 5003*b by linarith only [u,g])

theorem descent (r : clean n b z) (q : bottom n ≤ b) (h : z ≤ 2^b) :
    run z b ≤ 2^(next n b) := by
  obtain ⟨l,u⟩ := rate r q
  have v : 65*odds z b+41 ≤ 41*next n b := by
    unfold bottom at q
    unfold next
    split
    · rename_i p
      have := u p
      unfold pivot scale at p
      omega
    · omega
  have d : 3^odds z b*2 ≤ 2^(next n b) := by
    apply le_of_not_gt
    intro e
    apply (Nat.pow_lt_pow_left e (show (41:ℕ) ≠ 0 by decide)).not_ge
    rw [mul_pow,←pow_mul,←pow_mul,mul_comm _ 41,mul_comm (next n b) 41,pow_mul]
    apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 3^41 ≤ 2^65) _)).trans
    rw [←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right (by decide) v
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos b)
  apply (Nat.le_add_right _ _).trans ((IslandPortRatioFutureDrop.affine z b).trans _)
  have a := Nat.mul_le_mul_left (3^odds z b) (Nat.add_le_add_right h (2^b))
  linarith only [a,Nat.mul_le_mul_left (2^b) d]

theorem payment (q : bottom n ≤ b) :
    next n b < b ∧ 100*b+charge n (next n b) ≤ charge n b := by
  unfold bottom at q
  unfold charge next
  split <;> omega

theorem height (n : ℕ) : 2^bottom n ≤ 2^1200*(2*level n)^21 := by
  have t : 0<level n := by unfold level fee steps;positivity
  unfold bottom scale
  rw [pow_add,mul_comm 21,pow_mul,pow_succ' 2 (level n).log2]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.log2_self_le t.ne')) _)
#print axioms descent
end
end RapidCut
