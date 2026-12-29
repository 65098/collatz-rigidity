-- Lean 4.30.0-rc2. Direct compensation from the other edge.
import PeriodPath
namespace Q2ExtraPort
open CrossScale Clock24 SyracuseBalance StreamEdge PeriodMoment Q1PortBudget
noncomputable section

theorem one {y : ℕ} (h : y%3=2) : rho 1 y = 2 := by
  have a := PeriodAtom.step 0 y
  have b := PeriodAtom.step 0 (2*y)
  rw [PeriodAtom.no_branch 0 _ (by omega)] at b
  have k : (T 1 : Z (0+1)) = (y : Z (0+1)) := by
    apply (ZMod.natCast_eq_natCast_iff ..).mpr
    change 2%3 = y%3
    omega
  have j : ((2*(2*y):ℕ) : Z 1) = (y : Z 1) := by
    apply (ZMod.natCast_eq_natCast_iff ..).mpr
    change (2*(2*y))%3 = y%3
    omega
  have u : rho 1 (2*(2*y)) = rho 1 y := by unfold rho; rw [j]
  rw [PeriodAtom.branch,show period 0 = {1} by decide,Finset.sum_singleton,if_pos k,PeriodPath.init] at a
  linarith only [a,b,u]

theorem boost {x : ℕ} (o : x%2=1) :
    v 1 (T x) = 4 / (3*(x:ℝ)+1) := by
  have e : 2*T x = 3*x+1 := by unfold T; split <;> omega
  have a : 2*(T x:ℝ) = 3*x+1 := by exact_mod_cast e
  rw [v,one (show T x%3=2 by omega),←a]
  ring

theorem full {x : ℕ} (o : x%2=1) : v 0 x ≤ v 1 (T x) := by
  have a : (1:ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  rw [boost o,v,PeriodPath.init,div_le_div_iff₀ (by linarith) (by positivity)]
  linarith

theorem floor {n x : ℕ} {c : ℝ} (o : x%2=1) (a : c ≤ v n x)
    (b : c ≤ rho (n+1) (2*T x)) : c ≤ v (n+1) (T x) := by
  have e : 2*T x = 3*x+1 := by unfold T; split <;> omega
  have p : (0:ℝ)<x := by exact_mod_cast (show 0<x by omega)
  apply le_trans _ (PeriodPath.odd n x o)
  rw [stepWeight,if_neg (show x%2≠0 by omega),show v (n+1) (2*T x) = rho (n+1) (2*T x) / ((2*T x:ℕ):ℝ) from rfl,Nat.cast_mul,Nat.cast_ofNat,
      show 2*(T x:ℝ)=3*x+1 by exact_mod_cast e]
  field_simp
  nlinarith
#print axioms full
#print axioms floor
end
end Q2ExtraPort
