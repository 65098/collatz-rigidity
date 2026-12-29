-- Lean 4.19.0. EffectiveFee + unified Proofs.JointPair.
import EffectiveFee
namespace EffectiveScale
open EffectiveFee JointDelay TimelyJoint SharedShell TimedPair Classical

def count (d J : Nat) := (d+1)/(J-1)-43
def stop (d J : Nat) := count d J*(9*J)
def bottom (d J : Nat) := d+1-count d J*(J-1)

structure Fits (C d j J k M h w T W V : Nat) : Prop where
  large : j<d
  margin : 3*J≤k
  gap : h+3*k+10≤j
  g : 9*k≤j
  start : 2≤J
  cut : d+1-w*(J-1)≤h
  depth : w*(J-1)+9*J≤d+1
  time : T=w*(9*J)
  cap : 2*T<2^(d+1-w*(J-1))
  size : T*(2*2^d)<2^j*W
  size2 : T*(2*2^d)<(2^h-1)*V
  small : 4*C*(ScheduleShell.cost d j J k M h w T W V + billAt d J k T*d) ≤ 20^J*2^d

theorem fit {C d M r J : Nat} (base : 100≤r) (c : C≤2^r) (s : M≤2^r)
    (lo : 11200*r≤d) (high : d≤2^r) (e : J=112*r) :
    Fits C d (64*J) J (6*J) M (45*J) (count d J) (stop d J)
      (wide d (64*J) (stop d J)) (wide d (45*J) (stop d J)) := by
  let w := count d J
  have y : 43≤(d+1)/(J-1) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have a : w*(J-1)+43*(J-1)+(d+1)%(J-1)=d+1 := by
    rw [← Nat.add_mul,show w+43=(d+1)/(J-1) by unfold w count;omega,
      Nat.mul_comm,Nat.add_comm]
    exact Nat.mod_add_div _ _
  have b := Nat.mod_lt (d+1) (show 0<J-1 by omega)
  have l : w≤d := by
    have u := Nat.mul_le_mul_left w (show 1≤J-1 by omega)
    rw [Nat.mul_one] at u;omega
  have t : stop d J≤20*d := by
    have u := Nat.mul_le_mul_left w (show 9*J≤18*(J-1) by omega)
    rw [Nat.mul_left_comm w 18] at u
    change w*(9*J)≤_
    omega
  have cap : 2*stop d J<2^(d+1-w*(J-1)) := by
    have u := Nat.pow_le_pow_right (by decide : 0<2)
      (show r+6≤d+1-w*(J-1) by omega)
    rw [Nat.pow_add] at u
    omega
  have size := ExitDeadline.width (n:=stop d J) (by omega : 64*J≤d) (by omega)
  refine ⟨by omega,by omega,by omega,by omega,by omega,?_,?_,rfl,cap,
    Nat.lt_of_lt_of_le size (Nat.mul_le_mul_right _ (Nat.sub_le _ _)),
    ExitDeadline.width (by omega) (by omega),?_⟩
  · change d+1-w*(J-1)≤_
    omega
  · change w*(J-1)+_≤_
    omega
  · exact EffectiveFee.small C d _ J _ M _ _ _ r base c (by omega) high
      (by omega) (by omega) s (by omega) e (by omega) l t

theorem power (r : Nat) (p : 100≤r) : 11200*(r+1)≤2^r := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases g : r+1=100
    · rw [g];decide
    have := ih (by omega)
    rw [Nat.pow_succ];omega

theorem scale (d : Nat) (b : 1120000≤d) :
    ∃ r, 100≤r ∧ 11200*r≤d ∧ d≤2^r ∧ (r=100 ∨ 2^(r-1)<d) := by
  obtain ⟨r,⟨l,g⟩,m⟩ := FloorUnion.least (P:=fun r => 100≤r ∧ d≤2^r)
    ⟨d,by omega,Nat.le_of_lt Nat.lt_two_pow_self⟩
  by_cases a : r=100
  · exact ⟨r,l,by omega,g,.inl a⟩
  have t : 2^(r-1)<d := Nat.lt_of_not_ge fun v =>
    Nat.not_lt_of_ge (m (r-1) ⟨by omega,v⟩) (by omega)
  have u := power (r-1) (by omega)
  exact ⟨r,l,by omega,g,.inr t⟩
#print axioms fit
#print axioms scale
end EffectiveScale
