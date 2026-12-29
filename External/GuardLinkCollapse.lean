-- Lean 4.30.0-rc2. At a common first contraction time, compressed states decode exactly.
import GuardLinkCluster
namespace GuardLinkCollapse
open GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkPivot GuardLinkTotal
open GuardLinkRestart ForestGateFamily ForestGateUniversal StripGateBridge
open IslandPortRatioShift IslandRestart CrossScale Clock24 OddCharge Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ} {z v w : ℕ}
def raw (P : Port n) (x : ℕ) := X (P.D x) P.b
theorem scale {h} (a : 5000≤n) (p : InBlock h n) :
    B n h≤4*cap n*2^depth n h := by
  obtain ⟨_,_,e⟩ := tune a p
  have b := p.1
  have H : height n≤h := by unfold height;omega
  have D : IslandPortRatioRect.stop n h=StripGateClock.gap ((n+2)^6)+1+depth n h := by
    unfold IslandPortRatioRect.stop depth;omega
  unfold B
  rw [D,pow_add]
  apply Nat.mul_le_mul_right
  unfold StripGateClock.gap cap
  rw [pow_succ,pow_succ]
  have := Nat.log2_self_le (show 6*(n+2)^6 ≠ 0 by positivity)
  omega
theorem short (a : 5000≤n) (l : F.h k<F.h r)
    {P Q : Port n} (g : Chosen F j r k L R z v P) (f : Chosen F j r k L R z w Q)
    {x y} (t : x∈P.S) (u : y∈Q.S) (e : low P x=low Q y) :
    raw P x≤raw Q y+4*cap n*2^depth n (F.h k) := by
  have E := upstream a l g f t u e
  have R0 := (exactLow a l g f t u E).mp e
  obtain ⟨A,K,M,_,T⟩ := labels g t
  obtain ⟨C,_,N,_,U⟩ := labels f u
  have H := (recoverEq a A C (M.trans N.symm) (T.trans U.symm)).mp (.inl E)
  have eq : raw P x/B n (F.h k)=raw Q y/B n (F.h k) := by
    change IslandPortRatioDrift.src P x/_=IslandPortRatioDrift.src Q y/_
    rw [IslandPortRatioShift.split a l g t,IslandPortRatioShift.split a l f u,H,R0]
  have p := Nat.mod_add_div (raw P x) (B n (F.h k))
  rw [eq] at p
  have q := Nat.mod_add_div (raw Q y) (B n (F.h k))
  have := Nat.mod_lt (raw P x) (show 0<B n (F.h k) from Nat.two_pow_pos _)
  have s := scale a (show InBlock (F.h k) n from K ▸ (A.2 P.c).1)
  omega
theorem narrow {d x y t U : ℕ} (p : First d x t) (q : First d y t)
    (b : t≤U) (e : x≤y+4*U*2^d) : run x t≤run y t+5*U := by
  have h := box p.2
  unfold top at h
  rw [same p q] at h
  have s := Nat.mul_le_mul_left (3^odds y t) (show x+t*2^d≤y+5*U*2^d by
    have := Nat.mul_le_mul_right (2^d) b
    linarith only [this,e])
  have l := Nat.mul_le_mul_right (5*U) q.1
  have z := ordered y t
  unfold top OddCharge.base at z
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos t)
  linarith only [h,s,l,z]
theorem decode {d x y t U : ℕ} (p : First d x t) (q : First d y t)
    (b : t≤U) (e : x≤y+4*U*2^d) (f : y≤x+4*U*2^d)
    (m : run x t%(5*U+1)=run y t%(5*U+1)) : run x t=run y t := by
  have h := narrow p q b e
  have i := narrow q p b f
  have a := Nat.mod_add_div (run x t) (5*U+1)
  have c := Nat.mod_add_div (run y t) (5*U+1)
  rcases lt_trichotomy (run x t/(5*U+1)) (run y t/(5*U+1)) with l|l|l
  · have := Nat.mul_le_mul_left (5*U+1) (Nat.succ_le_of_lt l)
    rw [Nat.mul_succ] at this
    omega
  · rw [l] at a;omega
  have := Nat.mul_le_mul_left (5*U+1) (Nat.succ_le_of_lt l)
  rw [Nat.mul_succ] at this
  omega
#print axioms short
#print axioms decode
end
end GuardLinkCollapse
