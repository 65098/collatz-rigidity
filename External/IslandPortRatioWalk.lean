-- Lean 4.30.0-rc2. Dyadic normalization of 3^q x at fixed coarse precision.
import ForestDualRight
namespace IslandPortRatioWalk
open OrbitTurn GateTest CrossScale Clock24 Finset Classical
noncomputable section
def shift (q : ℕ) := (3^q).log2
def unit (q : ℕ) := 2^shift q
def walk (s q x : ℕ) := 3^q*x/(unit q*2^s)
theorem bounds (q : ℕ) : unit q≤3^q ∧ 3^q<2*unit q := by
  exact ⟨Nat.log2_self_le (by positivity),by rw [unit,← pow_succ'];exact Nat.lt_log2_self⟩
theorem start (s x : ℕ) : walk s 0 x=x/2^s := by simp [walk,unit,shift,show Nat.log2 1=0 by decide]
theorem step (q : ℕ) : unit (q+1)=2*unit q ∨ unit (q+1)=4*unit q := by
  obtain ⟨a,b⟩ := bounds q
  obtain ⟨c,d⟩ := bounds (q+1)
  rw [pow_succ] at c d
  have l : unit q<unit (q+1) := by omega
  have u : unit (q+1)<2^3*unit q := by omega
  unfold unit at *
  rw [← pow_add] at u
  have v := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp l
  have w := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp u
  rcases show shift (q+1)=shift q+1 ∨ shift (q+1)=shift q+2 by omega with h|h
  · left;rw [h,pow_succ']
  right;rw [h,add_comm,pow_add];rfl
theorem box (s q x : ℕ) :
    unit q*2^s*walk s q x ≤ 3^q*x ∧ 3^q*x<unit q*2^s*(walk s q x+1) := by
  unfold walk
  exact ⟨Nat.mul_div_le ..,(Nat.div_lt_iff_lt_mul (by unfold unit;positivity)).mp
    (Nat.lt_succ_self _) |>.trans_eq (mul_comm ..)⟩
theorem link (s q x : ℕ) : Link (walk s q x) (walk s (q+1) x) := by
  obtain ⟨a,b⟩ := box s q x
  obtain ⟨c,d⟩ := box s (q+1) x
  rw [pow_succ',mul_assoc 3] at c d
  have v (k : ℕ) (e : unit (q+1)=k*unit q) :
      k*walk s (q+1) x<3*(walk s q x+1) ∧ 3*walk s q x<k*(walk s (q+1) x+1) := by
    rw [e,mul_assoc k,mul_assoc k,mul_left_comm k (unit q*2^s)] at c d
    have t : 0<unit q*2^s := by unfold unit;positivity
    constructor
    · apply Nat.lt_of_mul_lt_mul_left (a:=unit q*2^s)
      rw [mul_left_comm _ 3]
      exact c.trans_lt (Nat.mul_lt_mul_of_pos_left b (by decide))
    apply Nat.lt_of_mul_lt_mul_left (a:=unit q*2^s)
    rw [mul_left_comm _ 3]
    exact (Nat.mul_le_mul_left 3 a).trans_lt d
  rcases step q with e|e
  · left;have := v 2 e;omega
  right;have := v 4 e;omega

theorem band {N s x : ℕ} (pos : 0<N) (p : 2^s*N≤x) (h : x≤2^s*(2*N)) (q : ℕ) :
    N≤walk s q x ∧ walk s q x<4*N := by
  obtain ⟨a,b⟩ := bounds q
  unfold walk
  constructor
  · rw [Nat.le_div_iff_mul_le (by unfold unit;positivity),mul_comm N, mul_assoc]
    exact Nat.mul_le_mul a p
  rw [Nat.div_lt_iff_lt_mul (by unfold unit;positivity)]
  exact (Nat.mul_le_mul_left _ h).trans_lt ((Nat.mul_lt_mul_of_pos_right b (by positivity :
    0<2^s*(2*N))).trans_eq (by ring))
theorem thin {s q x y : ℕ} (p : walk s q x=walk s q y) (h : x%2^s=y%2^s) : x=y := by
  have u {x y : ℕ} (v : walk s q x=walk s q y) (e : x%2^s=y%2^s) (l : x<y) : False := by
    have z := Nat.le_of_dvd (by omega : 0<y-x) ((Nat.modEq_iff_dvd' l.le).mp e)
    have a := Nat.mul_le_mul_left (3^q) (show x+2^s≤y by omega)
    have b := (box s q y).2
    rw [← v,mul_add,mul_one] at b
    rw [mul_add] at a
    have := (box s q x).1
    have := Nat.mul_le_mul_right (2^s) (bounds q).1
    omega
  exact le_antisymm (le_of_not_gt (u p.symm h.symm)) (le_of_not_gt (u p h))
#print axioms link
#print axioms thin
end
end IslandPortRatioWalk
