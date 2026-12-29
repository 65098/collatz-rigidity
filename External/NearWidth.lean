import NearLanding
namespace NearWidth
open Finset Classical CrossScale Clock24 PooledSource StoppedVariance
open FloorVisits LandingBudget NearLanding
noncomputable section
variable {k n b H x y z t R u : ℕ}

theorem wide (p : 2 ≤ k) (d : 20*k ≤ 100*n) (B : b ∈ cuts n k)
    (l : 2^(b-1) ≤ z) (w : t ≤ 20*k) : 4*t ≤ z := by
  obtain ⟨b1,b2⟩ := mem_Icc.mp B
  have grow (i : ℕ) (a : 10 ≤ i) : 10*(i+1) ≤ 2^i := by
    induction i,a using Nat.le_induction with
    | base => decide
    | succ i a ih => rw [pow_succ]; omega
  have := grow (b-1) (by omega)
  omega

theorem width (p : 2 ≤ k) (d : 20*k ≤ 100*n) (B : b ∈ cuts n k)
    (l : 2^(b-1) ≤ z) (w : t ≤ 20*k) :
    (cell n H k R b z t).card * 2^b ≤ 353*2^(100*n) := by
  have u := wide p d B l w
  have b2 := (mem_Icc.mp B).2
  let A := cell n H k R b z t
  rcases A.eq_empty_or_nonempty with e|v
  · change A.card * _ ≤ _
    simp [e]
  let x := A.min' v
  let y := A.max' v
  obtain ⟨p,c⟩ := mem_filter.mp (show x ∈ cell n H k R b z t from min'_mem A v)
  obtain ⟨q,r⟩ := mem_filter.mp (show y ∈ cell n H k R b z t from max'_mem A v)
  obtain ⟨x0,C⟩ := mem_filter.mp p
  have X := (mem_filter.mp x0).1
  have Y := (mem_filter.mp (mem_filter.mp q).1).1
  have eq := le_antisymm (PooledWidth.same Y X r c u) (PooledWidth.same X Y c r u)
  have line1 := LandingBudget.line (K:=88) c w (by exact_mod_cast C)
  have line2 := (GuardPackSpace.line r eq).1
  have dist : z*y ≤ z*x + 88*y := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos t)
    linarith only [Nat.mul_le_mul_right y line1,Nat.mul_le_mul_right x line2]
  have sub : A ⊆ Icc x y := fun _ p => mem_Icc.mpr ⟨min'_le _ _ p,le_max' _ _ p⟩
  have count := card_le_card sub
  rw [Nat.card_Icc] at count
  have xy : x ≤ y := min'_le _ _ (max'_mem A v)
  have dz : 2^b ≤ 2*z := by
    have e := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : b ≤ b-1+1)
    rw [pow_succ'] at e
    omega
  have sy := (mem_Ico.mp (mem_filter.mp Y).1).2
  have sb := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : b ≤ 100*n)
  apply le_trans (Nat.mul_le_mul_right (2^b) (show A.card ≤ y-x+1 by omega))
  have d1 := congrArg (fun j => z*j) (Nat.sub_add_cancel xy)
  dsimp at d1
  linarith only [dist,Nat.mul_le_mul_left (y-x) dz,d1,sb,sy]

def times (n H k R b z : ℕ) :=
  (range (20*k+1)).filter fun t => (cell n H k R b z t).Nonempty

theorem near (p : 2 ≤ k) (d : 20*k ≤ 100*n) (B : b ∈ cuts n k)
    (l : 2^(b-1) ≤ z) (P : t ∈ times n H k R b z) (Q : u ∈ times n H k R b z) :
    t < u + (10*R+50) := by
  obtain ⟨a,x,X⟩ := mem_filter.mp P
  obtain ⟨c,y,Y⟩ := mem_filter.mp Q
  have j := Nat.le_of_lt_succ (mem_range.mp a)
  have h := Nat.le_of_lt_succ (mem_range.mp c)
  have A := (mem_filter.mp (mem_filter.mp (mem_filter.mp X).1).1)
  have C := (mem_filter.mp (mem_filter.mp (mem_filter.mp Y).1).1)
  have ux : CentralSupport.delta t (odds x t) < R := lt_of_not_ge fun g => A.2 ⟨t,j,g⟩
  have uy : CentralSupport.delta u (odds y u) < R := lt_of_not_ge fun g => C.2 ⟨u,h,g⟩
  unfold CentralSupport.delta at ux uy
  have small := (mem_Ico.mp (mem_filter.mp A.1).1).2
  have large := (mem_Ico.mp (mem_filter.mp C.1).1).1
  have r := (GuardPackSpace.line (mem_filter.mp X).2 rfl).2
  have q := (GuardPackSpace.line (mem_filter.mp Y).2 rfl).1
  have e := wide p d B l j
  have oo := Competition.oddsBound x t
  have i := Nat.mul_le_mul_left (2^t) (show 2*odds x t ≤ z by omega)
  have g := Nat.mul_le_mul_left (3^odds x t) (show x ≤ 2*y by omega)
  have f : 2^t*z ≤ 4*3^odds x t*y := by linarith only [i,g,r]
  have v : 2^t*3^odds y u ≤ 4*2^u*3^odds x t := by
    apply Nat.le_of_mul_le_mul_right _ ((Nat.two_pow_pos _).trans_le large)
    linarith only [Nat.mul_le_mul_left (2^t) q,Nat.mul_le_mul_left (2^u) f]
  by_contra! o
  let m := (t-u-4)/5
  have D : odds x t ≤ odds y u+3*m := by unfold m;omega
  have U : u+4+5*m ≤ t := by unfold m;omega
  have K : 3^(3*m) ≤ 2^(5*m) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have L := Nat.pow_le_pow_right (by decide : 0 < 2) U
  have F := Nat.pow_le_pow_right (by decide : 0 < 3) D
  rw [pow_add,pow_add] at L
  rw [pow_add] at F
  have M := F.trans (Nat.mul_le_mul_left _ K)
  linarith only [v,Nat.mul_le_mul_right (3^odds y u) L,
    Nat.mul_le_mul_left (4*2^u) M,show 0 < 2^u * 3^odds y u * 2^(5*m) by positivity]
#print axioms near
end
end NearWidth
