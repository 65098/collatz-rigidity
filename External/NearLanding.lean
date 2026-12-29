import StoppedVariance
namespace NearLanding
open Finset Classical CrossScale Clock24 PooledSource StoppedVariance
open FloorVisits LandingBudget
noncomputable section
variable {k n b H x y z t R u : ℕ}

def cuts (n k : ℕ) := Icc (100*n-2*k) (100*n-k)
def normal (n H k R : ℕ) := (origin n H).filter fun x => ¬breach R x (20*k)
def retained (n H k R b : ℕ) := (normal n H k R).filter fun x => spent x (20*k) b ≤ 88
def cell (n H k R b z t : ℕ) := (retained n H k R b).filter fun x => Landing (2^b) x z t

theorem descent (p : 2 ≤ k) (d : 20*k ≤ 100*n) (v : R ≤ k)
    (X : x ∈ normal n H k R) : run x (20*k) ≤ 2^(100*n-2*k) := by
  obtain ⟨o,g⟩ := mem_filter.mp X
  have a := (mem_Ico.mp (mem_filter.mp o).1).2
  have h : CentralSupport.delta (20*k) (odds x (20*k)) < R :=
    lt_of_not_ge fun w => g ⟨_,le_rfl,w⟩
  unfold CentralSupport.delta at h
  have r : 3^odds x (20*k) ≤ 2^(17*k) := by
    have j : (3^odds x (20*k))^2 ≤ (2^(17*k))^2 := by
      rw [←pow_mul,←pow_mul]
      apply (Nat.pow_le_pow_right (by decide : 0<3)
        (by omega : odds x (20*k)*2 ≤ 21*k)).trans
      rw [show 17*k*2=34*k by omega,pow_mul,pow_mul]
      exact Nat.pow_le_pow_left (by decide : 3^21 ≤ 2^34) _
    rw [sq,sq] at j; exact le_of_not_gt fun e => j.not_gt (Nat.mul_self_lt_mul_self e)
  have e : x+2^(20*k) ≤ 2^(100*n+2) := by
    have := Nat.pow_le_pow_right (by decide : 0<2) d
    rw [pow_add]
    omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (20*k))
  apply (Nat.le_add_right _ _).trans ((IslandPortRatioFutureDrop.affine x (20*k)).trans _)
  apply (Nat.mul_le_mul r e).trans
  rw [←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem hit (p : 2 ≤ k) (d : 20*k ≤ 100*n) (v : R ≤ k)
    (B : b ∈ cuts n k) (X : x ∈ retained n H k R b) :
    ∃ t ≤ 20*k, ∃ z ∈ Icc (2^(b-1)) (2^b), x ∈ cell n H k R b z t := by
  obtain ⟨l,h⟩ := mem_Icc.mp B
  have u := (descent p d v (mem_filter.mp X).1).trans (Nat.pow_le_pow_right (by decide) l)
  obtain ⟨t,e,f⟩ := FloorUnion.least (P:=fun j => run x j ≤ 2^b) ⟨_,u⟩
  have g : Landing (2^b) x (run x t) t :=
    ⟨rfl,e,fun i I => lt_of_not_ge fun w => (f i w).not_gt I⟩
  refine ⟨t,f _ u,_,mem_Icc.mpr ⟨?_,e⟩,mem_filter.mpr ⟨X,g⟩⟩
  cases t with
  | zero =>
    have m := (mem_Ico.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp X).1).1).1).1
    exact (Nat.pow_le_pow_right (by decide) (by omega : b-1 ≤ 100*n)).trans m
  | succ t =>
    have j := g.2.2 t (Nat.lt_succ_self _)
    have : 2^b = 2^(b-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ b)]
    rw [run]
    unfold T
    split <;> omega

#print axioms hit
end
end NearLanding
