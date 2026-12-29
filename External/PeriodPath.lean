import PeriodAtom
import Q1PortBudget

/-! Propagation at actual integer states, even outside the chosen period. -/
namespace PeriodPath
open Finset CrossScale Clock24 Erdos1135.Tao SyracuseBalance StreamEdge PeriodMoment Q1PortBudget
noncomputable section

theorem init (x : ℕ) : rho 0 x = 1 := by
  have a := PeriodResidue.total 0
  rw [show period 0 = {1} by decide, sum_singleton, pow_zero] at a
  have e : (x : Z 0) = (↑(1:ℕ) : Z 0) := by exact Subsingleton.elim (α := ZMod 1) _ _
  simpa only [rho,e] using a

theorem even (n y : ℕ) : v n (2*y) ≤ v n y := by
  have b : rho n (2*y) ≤ 2*rho n y := by
    cases n with
    | zero => rw [init,init]; norm_num
    | succ n =>
      have u : 0 ≤ PeriodAtom.branch n y := by
        apply sum_nonneg
        intro x _
        split
        · exact StreamEdge.pos _ _
        · exact le_rfl
      linarith only [PeriodAtom.step n y,u]
  unfold v
  push_cast
  rw [← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    (by linarith only [b])) (by positivity)

theorem odd (n x : ℕ) (b : x%2=1) :
    stepWeight x * v n x + v (n+1) (2*T x) ≤ v (n+1) (T x) := by
  have h := SyracuseBalance.balance n (T x : Z (n+1))
  have j : P n x ≤ ∑ z : Z n, if syracStep n z 1 = (T x : Z (n+1)) then P n z else 0 := by
    have f := single_le_sum (f:=fun z : Z n =>
      if syracStep n z 1 = (T x : Z (n+1)) then P n z else 0)
      (fun z _ => by dsimp only;split;exact ENNReal.toReal_nonneg;exact le_rfl) (mem_univ (x:Z n))
    dsimp only at f
    rwa [if_pos (SyracusePair.up n x b).symm] at f
  have g : 3*rho n x + rho (n+1) (2*T x) ≤ 2*rho (n+1) (T x) := by
    unfold rho
    rw [pow_succ (3:ℝ) n,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_left j (by positivity : 0 ≤ (3:ℝ)^n),
      congrArg (fun r : ℝ => 3^n*r) h]
  have t : 2*T x=3*x+1 := by unfold T; split <;> omega
  have p : (0:ℝ)<x := by exact_mod_cast (show 0<x by omega)
  have u : (0:ℝ)<T x := by exact_mod_cast (show 0<T x by omega)
  have z : 2*(T x:ℝ)=3*x+1 := by exact_mod_cast t
  unfold stepWeight v
  rw [if_neg (by omega),← z,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  linarith only [g]

theorem move (n x : ℕ) :
    stepWeight x * v n x ≤ v (n+x%2) (T x) := by
  by_cases h : x%2=0
  · rw [h,add_zero,stepWeight,if_pos h,one_mul]
    have e := even n (x/2)
    rwa [show 2*(x/2)=x by omega,show x/2=T x by simp [T,h]] at e
  have b : x%2=1 := by omega
  rw [b]
  exact (le_add_of_nonneg_right (v_nonneg _ _)).trans (odd n x b)

#print axioms init
#print axioms even
#print axioms odd
#print axioms move
end
end PeriodPath
