-- Finite parameters for the moving branch. Lean 4.19 / 4.30.0-rc2.
import ResidueBranch
namespace BranchScale
open ResidueBranch PeriodicApprox PrimitiveRoots BranchFrame SharedShell StableBasin

theorem decay (r : Nat) : 2^(4*r)*19^(56*r)≤20^(56*r) := by
  rw [Nat.pow_mul,Nat.pow_mul,Nat.pow_mul,← Nat.mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

theorem polynomial (r : Nat) (lo : 10≤r) : 352*(9*(56*r)+1)≤2^(3*r) := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases s : r+1=10
    · rw [s];decide
    · rw [Nat.mul_succ 3 r,Nat.pow_add]
      have := ih (by omega)
      rw [show 2^3=8 by decide]
      omega

theorem sieve {r C d : Nat} (lo : 10≤r) (small : C≤2^r)
    (wide : 1009*r+3≤d) : SieveCost d (56*r) C := by
  let k := 56*r
  have m : 352*(9*k+1)*C ≤ 2^(4*r) := by
    apply Nat.le_trans (Nat.mul_le_mul (polynomial r lo) small)
    rw [← Nat.pow_add,show 3*r+r=4*r by omega];exact Nat.le_refl _
  have n : 352*(9*k+1)*C*19^k ≤ 20^k :=
    Nat.le_trans (Nat.mul_le_mul_right _ m) (decay r)
  have y : 8*C*offset k≤2^d := by
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 small))
    unfold offset
    rw [show 8=2^3 by decide,← Nat.pow_add,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold k;omega)
  have f : 2*(4*C*(22*(9*k+1)*(19^k*2^(d+1))))≤20^k*2^d := by
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ n)
    rw [Nat.pow_succ,show 352=2*4*22*2 by decide]
    exact Nat.le_of_eq (by ac_rfl)
  have g : 2*(4*C*(20^k*offset k))≤20^k*2^d := by
    apply Nat.le_trans _ (Nat.mul_le_mul_left (20^k) y)
    rw [show 8=2*4 by decide]
    exact Nat.le_of_eq (by ac_rfl)
  change 4*C*(22*(9*k+1)*(19^k*2^(d+1))+20^k*offset k)≤20^k*2^d
  rw [Nat.mul_add]
  omega

theorem cost {r C : Nat} (small : C≤2^r) : 704*C≤2^(r+10) := by
  rw [Nat.pow_add,Nat.mul_comm (2^r)]
  exact Nat.mul_le_mul (by decide) small

theorem base {r d H b A : Nat} (lo : 10≤r) (small : price A b≤2^r)
    (wide : 1009*r+3≤d) (mix : Lower H b (56*r) d A) :
    2^d≤2*price A b*shell (Base b) d :=
  ResidueBranch.base mix (by omega) (sieve lo small wide)

theorem keep {r d H b A m t M : Nat} {U : Nat → Nat}
    (lo : 10≤r) (small : price A b≤2^r) (wide : 1009*r+3≤d)
    (length : 378*(r+10+m)≤d+1)
    (mix : Lower H b (56*r) d A)
    (loss : 8*price A b*shell (Loss d t M U) d≤2^d) :
    2^d≤4*price A b*shell (Kept b d (r+10) m t M U) d :=
  BranchFrame.retain _ _ _ _ _ _ _ _ length (cost small) (base lo small wide mix) loss

#print axioms sieve
#print axioms keep
end BranchScale
