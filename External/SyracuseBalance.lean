import ColumnMoment
import Erdos1135.ND.PositiveDensity.CommonZFullReverseKernel
import Erdos1135.ND.PositiveDensity.ExplicitNumericalSyracuseMixing

namespace SyracuseBalance
open Finset Classical Erdos1135 Erdos1135.Tao Erdos1135.ND.PositiveDensity
noncomputable section
abbrev Z (s : ℕ) := ZMod (3^s)
def P (s : ℕ) (z : Z s) := syracPMFMassVector s z
def label (s : ℕ) (x : Z (s+1)) (y : Z s) (j : ℕ) :=
  ndSyracuseFullReverseLabelMass s x y ⟨j+1,by omega⟩

def posEquiv : ℕ ≃ ℕ+ where
  toFun j := ⟨j+1,by omega⟩
  invFun a := a.val-1
  left_inv _ := by simp
  right_inv a := by apply Subtype.ext;exact Nat.sub_add_cancel a.2

theorem shift (s : ℕ) (y : Z s) (a : ℕ+) :
    2*syracStep s y ⟨a.val+1,by omega⟩ = syracStep s y a := by
  unfold syracStep
  dsimp
  rw [←mul_assoc]
  congr 1
  let z : Z (s+1) := 2
  have e : (z^a.val)⁻¹*z^a.val = 1 := taoZModThreePow_inv_two_pow_mul _ _
  have f : (z^(a.val+1))⁻¹*z^(a.val+1) = 1 := taoZModThreePow_inv_two_pow_mul _ _
  change z*(z^(a.val+1))⁻¹ = (z^a.val)⁻¹
  calc
    _ = (z*(z^(a.val+1))⁻¹)*((z^a.val)⁻¹*z^a.val) := by rw [e,mul_one]
    _ = (z^a.val)⁻¹*((z^(a.val+1))⁻¹*z^(a.val+1)) := by rw [pow_succ z];ring
    _ = _ := by rw [f,mul_one]

theorem two {s : ℕ} (x y : Z s) : 2*x = 2*y ↔ x=y := by
  refine ⟨fun e => ?_,congrArg _⟩
  have j := congrArg (fun w : Z s => (2:Z s)⁻¹*w) e
  have f : (2:Z s)⁻¹*2 = 1 := by simpa using taoZModThreePow_inv_two_pow_mul s 1
  simpa only [←mul_assoc,f,one_mul] using j

theorem next (s : ℕ) (x : Z (s+1)) (y : Z s) (j : ℕ) :
    label s x y (j+1) = (1/2:ℝ)*label s (2*x) y j := by
  have e := shift s y ⟨j+1,by omega⟩
  dsimp at e
  unfold label ndSyracuseFullReverseLabelMass
  have u : syracStep s y ⟨j+1+1,by omega⟩ = x ↔ syracStep s y ⟨j+1,by omega⟩ = 2*x := by rw [←e,two]
  simp only [u,geom2PNat_apply_toReal]
  dsimp
  split <;> ring

theorem sumLabel (s : ℕ) (x : Z (s+1)) (y : Z s) :
    Summable (label s x y) := by
  have f := summable_ndSyracuseFullReverseLabelMass s x.val y
  rw [ZMod.natCast_zmod_val] at f
  exact posEquiv.summable_iff.mpr f

theorem splitLabel (s : ℕ) (x : Z (s+1)) (y : Z s) :
    2*(∑' j, label s x y j) = (∑' j, label s (2*x) y j) +
      (if syracStep s y 1 = x then P s y else 0) := by
  rw [(sumLabel s x y).tsum_eq_zero_add]
  simp_rw [next]
  rw [tsum_mul_left]
  have e : label s x y 0 = (if syracStep s y 1 = x then P s y else 0)/2 := by
    unfold label ndSyracuseFullReverseLabelMass P syracPMFMassVector
    rw [geom2PNat_apply_toReal]
    change (if syracStep s y 1 = x then _ * ((1/2:ℝ)^1) else 0) = _
    split <;> ring
  rw [e]
  ring

theorem link (s : ℕ) (x : Z (s+1)) :
    P (s+1) x = ∑ y : Z s, ∑' j, label s x y j := by
  unfold P syracPMFMassVector
  rw [←sum_ndSyracuseFullReverseLabelMass_eq_syracPMF]
  exact sum_congr rfl fun y _ => (posEquiv.tsum_eq _).symm

theorem balance (s : ℕ) (x : Z (s+1)) :
    2*P (s+1) x = P (s+1) (2*x) + ∑ y : Z s, if syracStep s y 1 = x then P s y else 0 := by
  rw [link,link,mul_sum,←sum_add_distrib]
  exact sum_congr rfl fun y _ => splitLabel s x y
#print axioms balance
#print axioms Erdos1135.ND.PositiveDensity.explicitSyracuseMixing_six
end
end SyracuseBalance
