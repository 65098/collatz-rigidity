-- Lean 4.19.0. EffectivePair.
import EffectivePair
namespace EffectiveScale
open TimelyJoint SharedShell TimedPair SharedTrace PrimitiveRoots
open CrossScale Clock24 FloorVisits OddCharge WordCover Classical

theorem stopBound {d J : Nat} (p : 2≤J) (g : 9≤d) : stop d J≤20*d := by
  have l : count d J*(J-1)≤d+1 := Nat.le_trans
    (Nat.mul_le_mul_right _ (Nat.sub_le ((d+1)/(J-1)) 43)) (by rw [Nat.mul_comm];exact Nat.mul_div_le _ _)
  have u := Nat.mul_le_mul_left (count d J) (show 9*J≤18*(J-1) by omega)
  rw [Nat.mul_left_comm (count d J) 18] at u
  unfold stop;omega

theorem pairClear (P : Nat → Prop) (C d : Nat)
    (b : 11200000≤d) (c : C≤d) (pos : 2^d<2*C*shell P d) :
    ∃ J, 11200≤J ∧ 1000*J≤d ∧ ∃ i<2^d, ∃ v<2^d, i≠v ∧
      Strong P d (64*J) J (6*J) 1 (bottom d J) (stop d J) (fun _ => 2^d+v) i ∧
      Strong P d (64*J) J (6*J) 1 (bottom d J) (stop d J) (fun _ => 2^d+i) v ∧
      LongClear d (2^d+i) 1 (fun _ => 2^d+v) ∧
      LongClear d (2^d+v) 1 (fun _ => 2^d+i) ∧
      Transfers (2^d+i) (2^d+v) (64*J) (6*J) (stop d J) := by
  obtain ⟨r,g,l,h,u,J,e,i,p,v,q,w,f,z,a⟩ := pair P C d (by omega) c pos
  have R := roomy b g u e
  have S := stopBound (by omega : 2≤J) (by omega : 9≤d)
  exact ⟨J,by omega,R,i,p,v,q,w,f,z,clear (by omega) R S f,clear (by omega) R S z,a⟩

theorem manyClear (P : Nat → Prop) (C d M : Nat) (U : Nat → Nat)
    (b : 11200000≤d) (c : C≤d) (s : M≤d) (pos : 2^d<2*C*shell P d) :
    2^d<4*C*tally (fun i => P (2^d+i) ∧ LongClear d (2^d+i) M U) (2^d) := by
  obtain ⟨r,g,l,h,u,J,e,a⟩ := scales (by omega : 1120000≤d) c s
  have f := TimelyJoint.retain P C d _ _ _ _ _ _ _ _ _ U pos
    a.large a.margin a.gap a.g a.start a.cut a.depth a.time a.cap a.size a.size2 a.small
  have R := roomy b g u e
  apply Nat.lt_of_lt_of_le f
  apply Nat.mul_le_mul_left
  unfold tally
  apply HubVariance.mono
  intro i _
  by_cases w : Strong P d (64*J) J (6*J) M (bottom d J) (stop d J) U i
  · have t := EffectiveScale.clear (by omega) R (stopBound (by omega) (by omega)) w
    unfold bottom at w
    simp [bit,w,w.1.1,t]
  · unfold bottom at w
    simp [bit,w]
#print axioms pairClear
#print axioms manyClear
end EffectiveScale
