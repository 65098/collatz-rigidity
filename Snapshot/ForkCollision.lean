import Proofs.ClockProgress
import ChargeLanding

/- First meeting of two trajectories with the same exit clocks. -/
namespace ForkCollision
open CrossScale Clock24 OddCharge ChargeLanding

def ExitAt (x H n : Nat) :=
  H < run x n ∧ ∀ i < n, run x i ≤ H

theorem aligned {x y H n i j : Nat} (p : ExitAt x H n) (q : ExitAt y H n)
    (a : i ≤ n) (b : j ≤ n) (same : run x i = run y j) : i = j := by
  by_cases h : i < j
  · have e : run x (i+(n-j)) = run y n := by
      rw [shifted,same,← shifted, Nat.add_sub_of_le b]
    have := p.2 (i+(n-j)) (by omega)
    have := q.1
    omega
  by_cases h' : j < i
  · have e : run y (j+(n-i)) = run x n := by
      rw [shifted,← same,← shifted, Nat.add_sub_of_le a]
    have := q.2 (j+(n-i)) (by omega)
    have := p.1
    omega
  omega

theorem clockAt {x y n i : Nat} (a : i ≤ n) (e : run x i = run y i)
    (k : odds x n = odds y n) : odds x i = odds y i := by
  rw [← Nat.add_sub_of_le a,splitOdds,splitOdds y,e] at k
  omega

theorem twoArms {v w z : Nat} (a : T v = z) (b : T w = z) (ne : v ≠ w) :
    (v%2=1 ∧ w%2=0 ∧ 3*v+1=2*z ∧ w=2*z) ∨
    (w%2=1 ∧ v%2=0 ∧ 3*w+1=2*z ∧ v=2*z) := by
  unfold T at a b
  split at a <;> split at b <;> omega

theorem unitArms {v z : Nat} (e : 3*v+1=2*z) :
    (v%3 ≠ 0 ↔ z%9=2 ∨ z%9=8) := by omega

theorem lossEq (x i : Nat) : loss x i + 3^(odds x i)*x = top x i := by
  exact Nat.sub_add_cancel (ordered x i)

theorem sameClock {x y i : Nat} (e : run x i = run y i) (k : odds x i = odds y i) :
    loss x i + 3^(odds x i)*x = loss y i + 3^(odds x i)*y := by
  rw [lossEq, k,lossEq]
  unfold top
  rw [e]

theorem beforeFork {x y d : Nat} (e : run x (d+1) = run y (d+1))
    (k : odds x (d+1) = odds y (d+1)) (a : run x d % 2 = 1) (b : run y d % 2 = 0) :
    odds x d + 1 = odds y d ∧
    3*loss x d + 2^d + 3^(odds y d)*x = loss y d + 3^(odds y d)*y ∧
    (3*loss x d + 2^d) % 3^(odds y d) = loss y d % 3^(odds y d) := by
  have u := sameClock e k
  rw [k, odds, b, Nat.add_zero,exactLoss,exactLoss y, a,b] at u
  simp only [if_false, if_true, Nat.one_ne_zero] at u
  refine ⟨by rw [odds,odds,a,b,Nat.add_zero] at k;exact k,u,?_⟩
  have v := congrArg (fun t => t % 3^(odds y d)) u
  simpa only [Nat.add_zero, Nat.add_mul_mod_self_left] using v

-- If the smaller input stayed high up to the common clock, its
-- correction must still be large enough to pay for the entire gap.
theorem separation {x y i M : Nat} (e : run x i = run y i) (k : odds x i = odds y i)
    (high : ∀ j < i, active x j → M < run x j) :
    (3*M+4)*y ≤ (3*M+4)*x + odds x i*y := by
  have t := early x i M high
  have w := lossEq x i
  have c := sameClock e k
  let D := 3*M+4
  let Q := 3^(odds x i)
  let r := odds x i
  change D*loss x i ≤ r*top x i at t
  change loss x i + Q*x = top x i at w
  change loss x i + Q*x = loss y i + Q*y at c
  change D*y ≤ D*x + r*y
  by_cases l : D ≤ r
  · have := Nat.mul_le_mul_right y l
    omega
  have h : (D-r)*top x i ≤ D*(Q*x) := by
    rw [Nat.sub_mul, ← w, Nat.mul_add D]
    rw [← w] at t
    omega
  have hy := Nat.mul_le_mul_left (D-r) (show Q*y ≤ top x i by omega)
  have f := Nat.le_trans hy h
  rw [Nat.mul_left_comm (D-r), Nat.mul_left_comm D] at f
  have hp : 0 < Q := Nat.pow_pos (by decide)
  have g := Nat.le_of_mul_le_mul_left f hp
  rw [Nat.sub_mul] at g
  omega

end ForkCollision
