-- Lean 4.30.0-rc2. Core IslandNine. External ActiveSeries, IslandDiagonal.
import GuardArmRange
import ActiveSeries
import IslandNine
namespace GuardArmJoint
open GateTest GuardArmRange GuardArmWalk GuardRunStack Real Filter AdjacentSmall
noncomputable section

def Keep (R M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (h t : ℕ) :=
  (IslandJoint.joint M Z h t ∧ IslandGap.Wide (R h) h t) ∧ Safe (tilt h) h t

theorem deep (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ R : ℕ → ℕ, Tendsto R atTop atTop ∧ Summable (IslandEscape.activeRate R) ∧
      ∀ (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ), (∀ h, M h≤2^(h/4)) →
        ¬Summable (rate (Keep R M Z)) := by
  obtain ⟨R,t,s,d⟩ := IslandDiagonal.wide bad ActiveWalk.shiftedFixed
  exact ⟨R,t,s,fun M Z room => GuardArmRange.transfer _ (d M Z room) tilt⟩

theorem band {R M Z h t} (g : Keep R M Z h t) :
    2*(R h+1)≤G h t ∧ Moderate h t ∧
    V 1 t h + V (-1) t h ≤4*h ∧ V (-1) t h≤h := by
  obtain ⟨a,b⟩ := g.1.2
  exact ⟨by unfold G;omega,moderate g.2,(budget t h).1,(budget t h).2.1⟩

theorem linear {h t : ℕ} (l : 160≤h) (p : Moderate h t) : G h t≤h+2 := by
  have a : (160:ℝ)≤h := by exact_mod_cast l
  have b : log (h+1:ℝ) ≤ h/16 := by
    have u := Real.log_le_sub_one_of_pos (show 0<((h:ℝ)+1)/32 by positivity)
    rw [Real.log_div (by positivity) (by norm_num),show (32:ℝ)=2^5 by norm_num,
      Real.log_pow] at u
    norm_num at u
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have g : Real.sqrt (h*log (h+1:ℝ)) ≤ (h:ℝ)/4 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) h)]⟩
  unfold Moderate at p
  exact_mod_cast (show (G h t:ℝ)≤h+2 by linarith)

theorem reject {s t : ℕ} (l : 152≤s) (w : IslandGap.Wide s (s+8) t) :
    ¬ Safe (tilt (s+8)) (s+8) t := by
  intro g
  have v := linear (by omega : 160≤s+8) (moderate g)
  unfold G at v
  unfold IslandGap.Wide at w
  omega

theorem nine (s : ℕ) (l : 152≤s) :
    ∃ k, 2^(s+8)≤IslandNine.x k ∧ IslandNine.x k<2*2^(s+8) ∧
      CrossScale.run (2*IslandNine.x k) 9=CrossScale.run (2*IslandNine.x k+2) 9 ∧
      IslandGap.Wide s (s+8) (IslandNine.x k) ∧ ¬Safe (tilt (s+8)) (s+8) (IslandNine.x k) := by
  obtain ⟨k,a,b,_,_,e,w⟩ := IslandNine.exampleShell s
  exact ⟨k,a,b,e,w,reject l w⟩

#print axioms deep
#print axioms band
#print axioms nine
end
end GuardArmJoint
