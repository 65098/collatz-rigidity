import SyracuseLift
namespace SyracuseReach
open Finset Classical Clock24 CrossScale NearLanding NearSites FloorVisits
open PooledSource StoppedVariance SyracuseLift NearColumns
noncomputable section
variable {n k H b x j c : ℕ}

theorem descent19 (p : 2 ≤ k) (d : 20*k ≤ 100*n)
    (X : x ∈ core n k H c) : run x (19*k) ≤ 2^(100*n-2*k) := by
  obtain ⟨o,g⟩ := mem_filter.mp (mem_filter.mp X).1
  have a := (mem_Ico.mp (mem_filter.mp o).1).2
  have h : CentralSupport.delta (19*k) (odds x (19*k)) < k :=
    lt_of_not_ge fun w => g ⟨_,by omega,w⟩
  unfold CentralSupport.delta at h
  have r : 3^odds x (19*k) ≤ 2^(16*k) := by
    apply (Nat.pow_le_pow_right (by decide : 0<3) (by omega : odds x (19*k) ≤ 10*k)).trans
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide : 3^10 ≤ 2^16) _
  have e : x+2^(19*k) ≤ 2^(100*n+2) := by
    have := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 19*k ≤ 100*n)
    rw [pow_add]
    omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (19*k))
  apply (Nat.le_add_right _ _).trans ((IslandPortRatioFutureDrop.affine x (19*k)).trans _)
  apply (Nat.mul_le_mul r e).trans
  rw [←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem hit (p : 2 ≤ k) (d : 20*k ≤ 100*n) (e : k*k ≤ n) (w : 200*j ≤ k)
    (big : 2^((A c+1)*(A c+1)) ≤ n)
    (B : b ∈ cuts (j+n) k) (X : x ∈ core n k H c) :
    ∃ t ≤ 20*k, run x t ∈ sites (j+n) H k b := by
  obtain ⟨l,h⟩ := mem_Icc.mp B
  have u : run x (19*k) ≤ 2^b := (descent19 p d X).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨t,f,g⟩ := FloorUnion.least (P:=fun i => run x i ≤ 2^b) ⟨_,u⟩
  have a : Landing (2^b) x (run x t) t :=
    ⟨rfl,f,fun i I => lt_of_not_ge fun y => (g i y).not_gt I⟩
  have o := (mem_filter.mp (mem_filter.mp (mem_filter.mp X).1).1).1
  have high : 2^b < x := (Nat.pow_lt_pow_right (by decide : 1<2)
    (by omega : b < 100*n)).trans_le (mem_Ico.mp o).1
  have clock := g _ u
  let r := 100*j
  refine ⟨t,by omega,mem_filter.mpr ⟨mem_Icc.mpr ⟨?_,f⟩,_,embed e (by omega : 100*j ≤ k) big X,
    r+t,by unfold r;omega,?_,f,?_⟩⟩
  · cases t with
    | zero => exact (Nat.pow_le_pow_right (by decide) (by omega : b-1 ≤ b)).trans high.le
    | succ t =>
      have q := a.2.2 t (Nat.lt_succ_self _)
      have : 2^b = 2^(b-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ b)]
      rw [run]
      unfold T
      split <;> omega
  · rw [shifted,(zeros r x).1]
  intro i I
  by_cases q : i ≤ r
  · have m := (zeros i (2^(r-i)*x)).1
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le q] at m
    rw [m]
    exact high.trans_le (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  rw [show i=r+(i-r) by omega,shifted,(zeros r x).1]
  exact a.2.2 _ (by omega)
#print axioms hit
end
end SyracuseReach
