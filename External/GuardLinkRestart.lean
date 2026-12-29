-- Lean 4.30.0-rc2. Recover the low landing without a wrap bit.
import GuardLinkFiber
import ForestCoreSlope
import IslandPortRatioFour
namespace GuardLinkRestart
open GuardDualTable StripTriStamp ForestGateFamily ForestGateUniversal CrossScale Clock24
open IslandRestart OddCharge Finset Classical
noncomputable section
variable {n : ℕ} {D E : Data n} {j k J K : Fin (n+1)}
theorem wrap {x y m e : ℕ} (_a : m≤x%(2*m)) (b : m≤y%(2*m))
    (p : x≤y+e) (q : y≤x+e) : x%(2*m)≤y%(2*m)+e := by
  by_cases h : x/(2*m)≤y/(2*m)
  · rcases h.eq_or_lt with v|v
    · have t := Nat.mod_add_div x (2*m)
      rw [v] at t
      have := Nat.mod_add_div y (2*m)
      omega
    have r := Nat.mul_le_mul_left (2*m) (show x/(2*m)+1≤y/(2*m) from v)
    rw [mul_add,mul_one] at r
    have := Nat.mod_add_div x (2*m)
    have := Nat.mod_add_div y (2*m)
    have := Nat.mod_lt x (show 0<2*m by by_contra! w; simp [show m=0 by omega] at *)
    omega
  have r := Nat.mul_le_mul_left (2*m) (show y/(2*m)+1≤x/(2*m) by omega)
  rw [mul_add,mul_one] at r
  have := Nat.mod_add_div x (2*m)
  have := Nat.mod_add_div y (2*m)
  have := Nat.mod_lt x (show 0<2*m by by_contra! w; simp [show m=0 by omega] at *)
  omega
def depth (n h : ℕ) := h-height n+1
def cap (n : ℕ) := 6*(n+2)^6
theorem transfer (a : 2^128≤n) (d : Ok D) (g : Ok E)
    (e : D.h k=E.h K) (m : tag D k=tag E K)
    (p : X D k≤X E K+cap n*2^depth n (D.h k)) :
    D.v k≤E.v K+3*cap n := by
  have T : D.t k=E.t K := congrArg (fun s : Tag => s.1.2.1) m
  have O : GuardDualTable.p D k=GuardDualTable.p E K := congrArg (fun s : Tag => s.1.2.2) m
  have r := (ForestCoreSlope.right a d k).2
  have u := (d.2 k).1.1
  have l : height n≤D.h k := by unfold height;omega
  have v : 3^GuardDualTable.p D k*2^depth n (D.h k)≤2^D.t k*2 := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (height n))
    rw [mul_assoc,←pow_add,show depth n (D.h k)+height n=D.h k+1 by unfold depth;omega,
      pow_succ,←mul_assoc,mul_right_comm (2^D.t k)]
    exact Nat.mul_le_mul_right _ r
  have f := GuardPackSpace.line (d.2 k).2.2.2.1 (show odds (X D k+1) (D.t k)=GuardDualTable.p D k from rfl)
  have b := ordered (X E K+1) (E.t K)
  unfold top at b
  rw [(g.2 K).2.2.2.1.1] at b
  change 3^GuardDualTable.p E K*(X E K+1)≤_ at b
  rw [←T,←O] at b
  have w : GuardDualTable.p D k≤cap n :=
    (ForestGateFiber.oddCount _ _).trans ((d.2 k).2.2.2.2.2.1.trans (Nat.mul_le_mul_left _ (d.2 k).1.2))
  have A := Nat.mul_le_mul_left (3^GuardDualTable.p D k) p
  have B := Nat.mul_le_mul_left (cap n) v
  have C := Nat.mul_le_mul_left (2^D.t k) w
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (D.t k))
  linarith only [A,B,C,f.2,b]
theorem force (a : 2^128≤n) (d : Ok D) (g : Ok E)
    (b : D.h k<D.h j) (f : E.h K<E.h J) (e : D.h k=E.h K) (m : tag D k=tag E K)
    (p : X D j≤X E J+cap n*2^depth n (D.h k))
    (q : X E J≤X D j+cap n*2^depth n (D.h k)) : D.v k=E.v K := by
  have down {A : Data n} (u : Ok A) {i l} (o : A.h i<A.h l) :
      X A l%(2*2^A.h i)=X A i ∧ 2^A.h i≤X A i := by
    rw [←pow_succ']
    exact ⟨Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.succ_le_succ o.le)),
      (mem_filter.mp (StripGateDual.edgeOf (mem_filter.mp (u.2 i).2.1).1)).2.1⟩
  obtain ⟨r,t⟩ := down d b
  obtain ⟨s,u⟩ := down g f
  rw [←e] at s u
  have i := wrap (r.symm ▸ t : 2^D.h k≤X D j%(2*2^D.h k))
    (s.symm ▸ u : 2^D.h k≤X E J%(2*2^D.h k)) p q
  have o := wrap (s.symm ▸ u : 2^D.h k≤X E J%(2*2^D.h k))
    (r.symm ▸ t : 2^D.h k≤X D j%(2*2^D.h k)) q p
  rw [r,s] at i o
  have L := transfer a d g e m i
  rw [e] at o
  have R := transfer a g d e.symm m.symm o
  have H : D.v k%radix n=E.v K%radix n := congrArg (fun s : Tag => s.2.2.2) m
  have z : 3*cap n<radix n := by
    have := Nat.lt_log2_self (n:=6*(n+2)^6)
    unfold cap radix StripGateClock.gap
    rw [pow_add]
    omega
  have x := Nat.mod_add_div (D.v k) (radix n)
  have y := Nat.mod_add_div (E.v K) (radix n)
  rcases lt_trichotomy (D.v k/radix n) (E.v K/radix n) with h|h|h
  · have := Nat.mul_le_mul_left (radix n) (show D.v k/radix n+1≤E.v K/radix n from h)
    rw [mul_add,mul_one] at this
    omega
  · rw [h] at x;omega
  have := Nat.mul_le_mul_left (radix n) (show E.v K/radix n+1≤D.v k/radix n from h)
  rw [mul_add,mul_one] at this
  omega
#print axioms force
end
end GuardLinkRestart
