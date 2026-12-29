-- Lean 4.19 / 4.30-rc2. Integer-scaled dyadic prefix sums.
import OrbitBirth
namespace OrbitPrefix
open OrbitBirth OrbitLeak OrbitPower PrimitiveRoots WordCover OddCharge GateTest Classical

noncomputable def acc (f : Nat → Nat) (K : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => 2*acc f K d + f (2^d*K)

theorem exactIslands (K d : Nat) :
    shell (2^d*K)+acc shell K d = 2^d*shell K+acc islands K d := by
  induction d with
  | zero => simp [acc]
  | succ d ih =>
    rw [acc,acc,Nat.pow_succ',Nat.mul_assoc 2 (2^d) K,Nat.mul_assoc 2 (2^d) (shell K)]
    have := (OrbitBirth.split (2^d*K)).1
    omega

theorem up (K d : Nat) :
    shell (2^d*K)+live (2^d*K)+acc shell K d ≤
      2^d*(shell K+live K)+2*debt K d := by
  induction d with
  | zero => simp [acc,debt]
  | succ d ih =>
    rw [acc,debt,Nat.pow_succ',Nat.mul_assoc 2 (2^d) K,Nat.mul_assoc 2 (2^d) (shell K+live K)]
    have := upBound (2^d*K)
    omega

theorem death (K d : Nat) :
    shell (2^d*K)+2^d*live K+acc shell K d ≤
      2^d*shell K+live (2^d*K)+2*acc (fun x => down (2*x)) K d := by
  induction d with
  | zero => simp [acc]
  | succ d ih =>
    rw [acc,acc,Nat.pow_succ',Nat.mul_assoc 2 (2^d) K,Nat.mul_assoc 2 (2^d) (shell K),
      Nat.mul_assoc 2 (2^d) (live K)]
    have := downBound (2^d*K)
    omega

theorem live_le (N : Nat) : live N≤N := by
  unfold live
  apply FloorUnion.cover _ (fun j t => t=N+j)
  · exact fun i l h => ⟨i-N,by have := h.1;omega,by have := h.1;omega⟩
  intro j _ i _ k _ a b
  omega

theorem bounds (K d : Nat) :
    acc shell K d ≤ 2^d*(shell K+K)+2*debt K d ∧
    acc shell K d ≤ 2^d*(shell K+K)+2*acc (fun x => down (2*x)) K d ∧
    acc shell K d ≤ 2^d*shell K+acc islands K d := by
  have h := up K d
  have u := death K d
  have j := exactIslands K d
  have l := live_le (2^d*K)
  have m := Nat.mul_le_mul_left (2^d) (live_le K)
  rw [Nat.mul_add] at h ⊢
  omega
#print axioms bounds
end OrbitPrefix
