import RapidLocal
namespace RapidScale
open RapidCut RapidPath RapidFiber RapidClock RapidBudget
noncomputable section
variable {n b : ℕ}
def k (n : ℕ) := n.log2/34+1
def index (n : ℕ) := 2^(2*k n)
def weight (u : ℕ) := 16*(20000000*u)^5
def factor (u : ℕ) := 1000000*u

theorem high (p : 90 ≤ k n) : 2^bottom (index n) ≤ n^12 := by
  have z : n≠0 := by intro e;subst n;norm_num [k] at p
  have v : (index n).log2 ≤ 2*k n :=
    (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
      (Nat.log2_self_le (show index n ≠ 0 by unfold index;positivity))
  have d := logarithm (index n)
  have y : bottom (index n) ≤ n.log2*12 := by unfold bottom;unfold k at *;omega
  apply (Nat.pow_le_pow_right (by decide : 0<2) y).trans
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.log2_self_le z) _

theorem growth (n : ℕ) : 2^(18*k n) ≤ PortResidualMask.level (index n) := by
  let y := index n
  have v : 2^(18*k n)=y^9 := by unfold y index;rw [←pow_mul];congr 1;omega
  rw [v]
  have h : y ≤ IslandPortRatioRelayFiber.steps y := by unfold IslandPortRatioRelayFiber.steps;omega
  have m : y ≤ y+1 := by omega
  unfold PortResidualMask.level PortResidualMask.fee
  apply le_trans _ (Nat.mul_le_mul (Nat.mul_le_mul_left 4 m)
    (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h 3)) m)
      (Nat.pow_le_pow_left m 4)))
  linarith only [Nat.zero_le (y^9)]

theorem rangeBound (p : 90 ≤ k n) (a : b ∈ levels n) :
    RapidLocal.T b ≤ 20000000*k n := by
  have l := (Finset.mem_Icc.mp a).2
  have r := logarithm n
  unfold RapidLocal.T
  unfold bottom at l
  unfold k at *
  omega

theorem reserve (p : 2^60 ≤ n) (a : b ∈ levels n) : 400000*b ≤ n := by
  have l := (Finset.mem_Icc.mp a).2
  have r := ample p
  unfold bottom at l;omega

theorem money (p : 90 ≤ k n) (a : b ∈ levels n) :
    (RapidLocal.lost (index n) b).card*2^(18*k n) ≤ weight (k n)*2^b := by
  apply (Nat.mul_le_mul_left _ (growth n)).trans
  exact (RapidLocal.costBound ..).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (rangeBound p a) 5)))

theorem radBound (n : ℕ) : rad n n ≤ (100*(k n:ℝ))*2^(17*k n) := by
  have m := RapidCut.logBound n
  have h : scale n ≤ 400*k n := by have := logarithm n;unfold k;omega
  have d : n ≤ 2^(34*k n) := Nat.lt_log2_self.le.trans
    (Nat.pow_le_pow_right (by decide) (by unfold k;omega))
  have g : 1 ≤ k n := by unfold k;omega
  have z : Real.log (PortResidualMask.level n) ≤ 5000*(k n:ℝ)^2 := by
    have l : (scale n:ℝ) ≤ 400*k n := by exact_mod_cast h
    have e : (1:ℝ) ≤ k n := by exact_mod_cast g
    nlinarith only [m,l,e,sq_nonneg ((k n:ℝ)-1)]
  have e : (n:ℝ) ≤ (2^(17*k n):ℝ)^2 := by
    rw [←pow_mul,show 17*k n*2=34*k n by omega]
    exact_mod_cast d
  unfold rad IslandPortRatioFutureTail.radius
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (pow_nonneg (by norm_num) _),?_⟩
  linarith only [mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_right e (sq_nonneg (k n:ℝ))]

theorem clocks (n : ℕ) : span n ≤ 3*factor (k n)*2^(17*k n) := by
  have h : RapidClock.error n ≤ 200000*k n*2^(17*k n) := by
    apply Nat.ceil_le.mpr
    push_cast
    linarith only [radBound n]
  have p : 0<k n*2^(17*k n) := Nat.mul_pos (by unfold k;omega) (Nat.two_pow_pos _)
  unfold span factor
  linarith only [h,p]
#print axioms clocks
end
end RapidScale
