-- Lean 4.30.0-rc2. An explicit range for narrow clocks at every fine scale.
import StripClock
import GuardClockShift
namespace StripSpan
open StripClock StripNoise IslandLadderLog GuardClockReuse IslandPortTower Filter

theorem cubic (n : ℕ) (u : 128≤n) : 2^40*(n+1)^3≤2^n := by
  induction n,u using Nat.le_induction with
  | base => decide
  | succ n a ih =>
    have t := Nat.pow_le_pow_left (by omega : 4*(n+1+1)≤5*(n+1)) 3
    have e : (n+1+1)^3≤2*(n+1)^3 := by
      rw [mul_pow,mul_pow] at t;omega
    rw [pow_succ 2 n]
    exact (Nat.mul_le_mul_left _ e).trans (by linarith only [ih])

theorem small {h : ℕ} (l : 2^128≤h) : 100*span h+100*step h+100≤h := by
  let q := h.log2+1
  let b := ((h+1)*q).sqrt+1
  have m : 128≤h.log2 := (Nat.le_log2 (by omega : h≠0)).mpr l
  have u : 2^40*q^3≤h := (cubic _ m).trans (Nat.log2_self_le (by omega))
  have j : 1≤q := by unfold q;omega
  have v : q≤q^3 := by simpa using Nat.pow_le_pow_right j (by decide : 1≤3)
  have p : 1≤(h+1)*q := Nat.mul_pos (by omega) j
  have t : 1≤((h+1)*q).sqrt := Nat.sqrt_le_sqrt p
  have r : b^2≤4*((h+1)*q) := by
    have g := Nat.sqrt_le' ((h+1)*q)
    have f := Nat.pow_le_pow_left (by unfold b;omega : b≤2*((h+1)*q).sqrt) 2
    rw [mul_pow] at f;omega
  have bnd : (112000*q*b)^2≤h^2 := by
    calc
      _ ≤ (112000*q)^2*(4*((h+1)*q)) := by rw [mul_pow];exact Nat.mul_le_mul_left _ r
      _ = 50176000000*q^3*(h+1) := by ring
      _ ≤ 2^40*q^3*h := by
        rw [mul_right_comm,mul_right_comm (2^40)]
        exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ h^2 := by rw [pow_two];exact Nat.mul_le_mul_right _ u
  have e : 112000*q*b≤h := by
    by_contra! w
    exact bnd.not_gt (Nat.pow_lt_pow_left w (by decide : (2:ℕ)≠0))
  change 100*(10*(8*q*(7*b))+7)+100*(32768*q)+100≤h
  have c : 2^40*q≤h := (Nat.mul_le_mul_left _ v).trans u
  exact (by linarith only [e,c,l])

theorem half {h : ℕ} (l : 2^128≤h) : Fits h (h/2) ∧
    6*span h+step h+8≤h/2 := by
  have z := small l
  have a : 6*h≤2^step h := by
    have b := Nat.pow_le_pow_right (by decide : 0<2)
      (show 3+(h.log2+1)≤step h by unfold step;omega)
    rw [pow_add] at b
    have := Nat.lt_log2_self (n:=h)
    omega
  exact ⟨GuardClockShift.half ⟨by omega,a⟩ (by omega),by omega⟩
#print axioms small
#print axioms half
end StripSpan
