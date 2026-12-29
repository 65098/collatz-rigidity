import FloorExitDyadic

/-! Each extra dyadic level requires at least one odd step between
the lower source and the upper exit. -/
namespace FloorTransferDepth
open Q1Retention EventualFloorFlow
variable {j k d d₀ i b : ℕ}

theorem distance (h : b<2^j) (e : exit (2^k) (S^[d] b)) : k ≤ d+j := by
  have v := (FloorGoodHeight.growth b d).trans_lt
    (Nat.mul_lt_mul_of_pos_left h (Nat.two_pow_pos d))
  have t := (location e).2.1.trans_lt (Nat.mul_lt_mul_of_pos_left v (by decide : 0<2))
  rw [←pow_add,←pow_succ'] at t
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp t)

theorem bound (u : d+j≤d₀+k) (p : i≤d) (h : b<2^j)
    (e : exit (2^k) (S^[d-i] b)) : i≤d₀ := by
  have := distance h e
  omega

theorem dyadic (l : 1≤j) (s : j≤k) (p : i≤(k-1)/4+2) (h : b<2^j)
    (e : exit (2^k) (S^[((k-1)/4+2)-i] b)) : i≤(j-1)/4+2 :=
  bound (by omega) p h e

#print axioms distance
#print axioms bound
#print axioms dyadic
end FloorTransferDepth
