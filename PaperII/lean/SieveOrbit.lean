import Q1LowTransfer
import SieveSmooth
namespace Q2Audit
open RankAudit RankAudit.Clock Finset
theorem boundsRun (x t : ℕ) :
    3^clock x t * x ≤ 2^t * run x t ∧
    2^t * run x t + 3^clock x t ≤ 3^clock x t * (x + 2^t) := by
  induction t generalizing x with
  | zero => simp [run,clock]
  | succ t ih =>
    obtain ⟨l,h⟩ := ih (step x)
    have e : 2 * step x = 3^(x%2) * x + (x%2) := by
      unfold step
      by_cases z : x%2=0
      · rw [if_pos z,z,pow_zero]; omega
      · rw [if_neg z,show x%2=1 by omega,pow_one]; omega
    have w : run x (t+1) = run (step x) t := by simp [run,Function.iterate_succ_apply]
    rw [w,clock,pow_add,pow_succ']
    have a : 3^clock (step x) t * (2*step x) =
        3^clock (step x) t * (3^(x%2) * x + (x%2)) := congrArg _ e
    have pl : 1 ≤ 2^t := Nat.one_le_pow _ _ (by decide)
    by_cases z : x%2=0
    · rw [z,pow_zero] at a ⊢
      constructor <;> nlinarith [Nat.zero_le (3^clock (step x) t)]
    · rw [show x%2=1 by omega,pow_one] at a ⊢
      constructor <;> nlinarith [Nat.mul_le_mul_left (3^clock (step x) t) pl]

theorem noReturn {y d t : ℕ} (hy : 2 * 3^d * 3^d < y)
    (hd : clock y t ≤ d) (he : run y t = y) : t = 0 := by
  obtain ⟨l,u⟩ := boundsRun y t
  rw [he] at l u
  have yp : 0 < y := by omega
  let a := 3^clock y t
  have h : a ≤ 3^d := Nat.pow_le_pow_right (by decide) hd
  have ap : 1 ≤ a := Nat.one_le_pow _ _ (by decide)
  have ab : a ≤ 2^t := Nat.le_of_mul_le_mul_right l yp
  change 2^t*y+a ≤ a*(y+2^t) at u
  have hb : y > 2*a*a := lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left 2 h) h) hy
  have lt : 2^t ≤ 2*a := by
    by_contra! hh
    have hh' : 2*a < y := by nlinarith
    nlinarith [Nat.mul_lt_mul_of_pos_right hh yp, Nat.mul_lt_mul_of_pos_right hh' (by positivity : 0 < 2^t)]
  have eq : a = 2^t := by
    by_contra ne
    have h' : a+1 ≤ 2^t := by omega
    nlinarith [Nat.mul_le_mul_right y h', Nat.mul_le_mul_left a lt]
  cases t with
  | zero => rfl
  | succ t =>
    have h2 : 2 ∣ a := eq.symm ▸ (show 2 ∣ 2^(t+1) by rw [pow_succ]; exact Nat.dvd_mul_left _ _)
    exact False.elim ((by decide : ¬ 2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow h2))

theorem clockInj {x y d i j : ℕ} (hy : 2 * 3^d * 3^d < y)
    (hi : run x i = y) (hj : run x j = y) (ci : clock x i ≤ d) (cj : clock x j ≤ d) :
    i = j := by
  suffices aux : ∀ u v, u ≤ v → run x u = y → run x v = y → clock x v ≤ d → u = v by
    rcases le_total i j with h|h
    · exact aux i j h hi hj cj
    · exact (aux j i h hj hi ci).symm
  intro u v le hu hv hd
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨f,g⟩ := compose x u t
  rw [hu,hv] at f
  rw [hu] at g
  have := noReturn hy (show clock y t ≤ d by omega) f.symm
  omega

theorem timeBound {x y d Y t : ℕ} (hy : 2 * 3^d * 3^d < Y) (le : Y ≤ y)
    (hx : x ≤ Y*2^d) (hd : clock x t ≤ d) (he : run x t = y) : t ≤ 3*d+1 := by
  obtain ⟨_,u⟩ := boundsRun x t
  rw [he] at u
  have a : 3^clock x t ≤ 3^d := Nat.pow_le_pow_right (by decide) hd
  have b : 3^d ≤ 2^(2*d) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _
  have h : 2 * 3^clock x t < y := by
    have : 1 ≤ 3^d := Nat.one_le_pow _ _ (by decide)
    nlinarith
  have u' : 2^t * y ≤ 2 * 3^clock x t * x := by nlinarith [Nat.mul_le_mul_right (2^t) h.le,Nat.zero_le (3^clock x t)]
  have e : 2^t ≤ 2^(3*d+1) := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < y)
    calc
      _ ≤ _ := u'
      _ ≤ 2 * 2^(2*d) * (y*2^d) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 (a.trans b)) (hx.trans (Nat.mul_le_mul_right _ le))
      _ = _ := by rw [show 3*d+1=2*d+d+1 by omega,pow_succ,pow_add];ring
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp e
end Q2Audit
#print axioms Q2Audit.clockInj
