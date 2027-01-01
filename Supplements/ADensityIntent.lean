import DensityFloor
namespace AuditDensity
open CentralSupport

theorem whole_center {n d s : ℕ} (hn : 16 ≤ n)
    (lo : 7*(n*n)/4 ≤ d) (hi : d ≤ 2*(n*n)) (hs : cost d s ≤ 2*4*d) :
    2*2^(n*n) < 3^s := by
  have v : delta d s ≤ 4*n := by
    unfold cost at hs
    by_contra! h
    nlinarith
  unfold delta at v
  have q : 16*n ≤ n*n := by nlinarith
  let k := n*n/3+2
  have a : n*n+1 < 3*k := by unfold k; omega
  have b : 2*k ≤ s := by unfold k; omega
  rw [mul_comm,←pow_succ]
  apply lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide : 1 < 2) a)
  rw [pow_mul]
  apply le_trans (Nat.pow_le_pow_left (by decide : 2^3 ≤ 3^2) k)
  rw [←pow_mul]
  exact Nat.pow_le_pow_right (by decide) b

theorem notSafe {n d x : ℕ} (hn : 16 ≤ n)
    (lo : 7*(n*n)/4 ≤ d) (hi : d ≤ 2*(n*n)) (hx : TernaryBand.Shell d x)
    (hs : cost d (Clock24.odds x d) ≤ 2*4*d) :
    ¬ HeightGain.Safe (2*2^(n*n)) (CrossScale.run x d) := by
  rintro ⟨j,_,g⟩
  exact ((whole_center hn lo hi hs).trans_le (TernaryBand.band hx).1).not_ge (g 0 (Nat.zero_le _))

#print axioms whole_center
#print axioms notSafe
end AuditDensity
