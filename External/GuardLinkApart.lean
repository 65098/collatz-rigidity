-- Lean 4.30.0-rc2. At a fixed first contraction clock the designated arms both preserve order.
import GuardLinkCollapse
namespace GuardLinkApart
open GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkRestart GuardLinkTwinKeys
open GuardLinkSpacing GuardLinkAdjacency IslandRestart CrossScale Clock24 OddCharge Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ} {z v w : ℕ}
def gap (n : ℕ) := 3*(n+2)^6
theorem firstRatio {d x t : ℕ} (p : First d x t) :
    2^t < 2*(3^odds x t*2^d) := by
  cases t with
  | zero => simp [odds];have := Nat.two_pow_pos d;omega
  | succ t =>
    have h := p.2 t (by omega)
    unfold Hit at h
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le (lt_of_not_ge h)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<3)
        (show odds x t≤odds x (t+1) by rw [odds];omega)))) (by decide)
theorem back {d x y t : ℕ} (p : First d x t) (q : First d y t) (b : t≤cap n)
    (s : run x t≤run y t+gap n) : x≤y+3*width n d := by
  have h := third q.2
  have u := ordered x t
  unfold top OddCharge.base at *
  rw [same p q] at u
  have o := (ForestGateFiber.oddCount y t).trans b
  have a := Nat.mul_le_mul_left (3^odds y t) (Nat.mul_le_mul_right (2^d)
    (show odds y t≤2*gap n by unfold cap at o;unfold gap;omega))
  have c := Nat.mul_le_mul_left (2^t) s
  have f := Nat.mul_le_mul_right (gap n) (firstRatio q).le
  apply Nat.le_of_mul_le_mul_left _ (show 0<3^odds y t by positivity)
  change _≤3^odds y t*(y+3*(gap n*2^d))
  linarith only [h,u,a,c,f,show 0≤3^odds y t*(gap n*2^d) from Nat.zero_le _]
theorem apart (a : 2^128≤n) (l : F.h k<F.h r)
    {P Q : Port n} (g : Chosen F j r k L R z v P) (f : Chosen F j r k L R z w Q)
    (e : v≠w) (h : src P≤src Q) {t c : ℕ} (b : t≤cap n)
    (p : First (depth n (F.h k)) (src P+c) t) (q : First (depth n (F.h k)) (src Q+c) t) :
    run (src P+c) t+gap n<run (src Q+c) t := by
  by_contra! s
  obtain ⟨A,K,M,T,_⟩ := labels g g.2.1
  obtain ⟨G,J,N,U,_⟩ := labels f f.2.1
  have V := (back q p b s).trans (Nat.add_le_add_left (wide n (F.h k)) _)
  have H : src Q≤src P+sep n (F.h k) := by omega
  rw [←K] at H
  have Y := forceWide (j:=P.b) (J:=Q.b) a A G (by omega) (by omega)
    (K.trans J.symm) (T.trans U.symm) (h.trans (Nat.le_add_right ..)) H
  exact e (g.2.2.2.2.1.symm.trans (Y.trans f.2.2.2.2.1))
#print axioms apart
end
end GuardLinkApart
