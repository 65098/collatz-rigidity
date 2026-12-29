-- Lean 4.30.0-rc2. Two simultaneous exclusion lists at different heights.
import IslandPortGateNormal
namespace IslandPortGateLists
open ForestGateFamily ForestGateUniversal IslandPortGateNormal IslandPortDigitAfter
open GuardClockTail StripGateClock Finset Classical Real
noncomputable section
def irregular (n : ℕ) := (range (2^(height n+1))).filter fun x => breach (horizon n) x (horizon n)
def many (n : ℕ) := 2^(height n-220*extra n/1000)
theorem scale {n j : ℕ} (a : 2^128≤n) (u : InBlock j n) :
    j/20≤lower n ∧ lower n<height n ∧ height n≤j/10 ∧
    1048576*(clock j+1)≤extra n ∧ gap j≤clock j ∧ j+1≤2^clock j ∧ n+1≤j+1 := by
  have r : 20≤n := by omega
  have v := Nat.pow_le_pow_left (show 20*(n+2)≤21*(n+1) by omega) 6
  rw [mul_pow,mul_pow] at v
  obtain ⟨l,h⟩ := u
  have k := Nat.le_self_pow (by decide : 6≠0) (n+1)
  have p : 128≤(7*j).log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  have t := (StripSpan.cubic _ p).trans (Nat.log2_self_le (by omega))
  have q : 2^40*((7*j).log2+1)≤7*j := (Nat.mul_le_mul_left _
    (Nat.le_self_pow (by decide : 3≠0) _)).trans t
  have b : gap j≤clock j :=
    (Nat.log2_lt (by omega : 6*j≠0)).mpr ((show 6*j≤7*j by omega).trans_lt Nat.lt_log2_self)
  have c : j+1≤2^clock j := (show j+1≤7*j by omega).trans (Nat.lt_log2_self.le)
  unfold lower height extra clock at *;omega

theorem firstCost {n j : ℕ} (a : 2^128≤n) (u : InBlock j n) :
    (j+1)^4*(irregular n).card≤2^span j (height n) := by
  obtain ⟨_,_,_,f,b,c,_⟩ := scale a u
  obtain ⟨_,r,_,g,h⟩ := shape (show 20≤n by omega)
  have l : horizon n≤height n+1 := by omega
  have z := IslandLadderMass.repeatTail (k:=extra n/6+1) l
  unfold IslandRestartMass.F at z
  rw [StripLaw.count,div_le_iff₀ (by positivity),neg_div,exp_neg,← div_eq_mul_inv,
    div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at z
  change ((irregular n).card:ℝ)*exp (horizon n/32768:ℝ)≤2*2^(height n+1) at z
  have e : (2:ℝ)^(5*clock j+2)≤exp (horizon n/32768:ℝ) := by
    apply (pow_le_pow_left₀ (by norm_num) (show (2:ℝ)≤exp 1 by
      linarith [add_one_le_exp (1:ℝ)]) _).trans
    rw [← exp_nat_mul,mul_one,exp_le_exp,le_div_iff₀ (by positivity)]
    exact_mod_cast (show (5*clock j+2)*32768≤horizon n by omega)
  have y : (irregular n).card*2^(5*clock j+2)≤2*2^(height n+1) := by
    exact_mod_cast (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (irregular n).card)).trans z
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (gap j+2))
  rw [mul_comm ((j+1)^4),mul_assoc,← pow_add,show span j (height n)+(gap j+2)=height n+1+1 by unfold span;omega,pow_succ' 2 (height n+1)]
  apply le_trans _ y
  apply Nat.mul_le_mul_left
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left c 4)).trans
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)
theorem secondCost {n j : ℕ} (a : 2^128≤n) (u : InBlock j n) :
    (j+1)^4*(many n*(n+1))≤2^span j (lower n) := by
  obtain ⟨_,_,_,f,b,c,l⟩ := scale a u
  have r := shape (show 20≤n by omega)
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left c 4) (Nat.mul_le_mul_left _ (l.trans c))).trans
  unfold many
  rw [← pow_mul,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold span lower;omega)
#print axioms firstCost
#print axioms secondCost
end
end IslandPortGateLists
