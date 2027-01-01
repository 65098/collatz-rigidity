import StripCoupledWide
namespace RightWide
open Clock24 StripCoupledWide
theorem shell {j i a : ℕ} (p : 0<j) (l : i<2^(39996*j)) (q : a≤1) :
    2^(40000*j) ≤ X j i + a ∧ X j i + a < 2^(40000*j+1) := by
  have t := Nat.mul_le_mul_left (2^(4*j)) (show i+1≤2^(39996*j) from l)
  rw [Nat.mul_succ,←pow_add,show 4*j+39996*j=40000*j by omega] at t
  have h := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 1≤4*j)
  unfold X; rw [pow_succ]; omega

theorem exactOdd (j t : ℕ) :
    odds (X j t) (4*j)=0 ∧ odds (X j t+1) (4*j)=2*j := by
  constructor
  · rw [X,show 2^(40000*j)+2^(4*j)*t=0+2^(4*j)*(2^(39996*j)+t) by
      rw [mul_add,←pow_add,show 4*j+39996*j=40000*j by omega];omega,
      (DeepFork.shadow ..).1,(ExplicitStart.zeroPair _).2]
  rw [X,show 2^(40000*j)+2^(4*j)*t+1=1+2^(4*j)*(2^(39996*j)+t) by
      rw [mul_add,←pow_add,show 4*j+39996*j=40000*j by omega];omega,(DeepFork.shadow ..).1,
      show 4*j=2*(2*j) by omega,(ExplicitStart.onePair _).2]
#print axioms shell
#print axioms exactOdd
end RightWide
