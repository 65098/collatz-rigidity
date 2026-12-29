-- Lean 4.19 / 4.30.0-rc2. Sharp finite clocks at the end of an ascent.
import RiseClock
namespace RiseExact
open CrossScale Clock24 GuardSwitch

theorem ceiling (y i : Nat) : 2^i*(run y i+1)≤3^i*(y+1) := by
  induction i with
  | zero => simp [run]
  | succ i ih =>
    have w : 2*(T (run y i)+1)≤3*(run y i+1) := by unfold T;split <;> omega
    rw [run,Nat.pow_succ,Nat.mul_assoc,Nat.pow_succ', Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left (2^i) w)
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ ih

theorem prior {a k y i : Nat} (c : 2^k ∣ a+1) (l : y<a) (e : i≤k+1) :
    2*(run y i+1)<3*(run a k+1) := by
  have w := Nat.mul_le_mul_left (2^(k+1-i)) (ceiling y i)
  rw [← Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel e] at w
  have z := Nat.le_trans w (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2≤3) (k+1-i)))
  rw [← Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel e,Nat.pow_succ 2] at z
  apply Nat.lt_of_mul_lt_mul_left (a:=2^k)
  rw [Nat.mul_left_comm (2^k) 3,GuardImpostor.climb c,← Nat.mul_assoc (2^k) 2,
    ← Nat.mul_assoc 3,← Nat.pow_succ']
  exact Nat.lt_of_le_of_lt z (Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by decide)))

theorem firstEven {a k y i t : Nat} (p : 1<a) (c : 2^k ∣ a+1)
    (l : y<a) (g : 3^i ∣ a-1) (time : t≤k+1)
    (even : run a k%2=0) (unit : run a k%3=2)
    (big : 2*a≤run a k) : run y i ≠ run a t := by
  intro z
  by_cases r : t≤k
  · exact GuardImpostor.check p (Nat.dvd_trans (Nat.pow_dvd_pow 2 r) c) l
      (Nat.dvd_trans (Nat.pow_dvd_pow 3 (Nat.sub_le _ _)) g) z
  rw [show t=k+1 by omega,run] at z
  cases i with
  | zero => simp [run,T,even] at z;omega
  | succ i =>
    have h : run y i=run a k := by
      rw [run] at z
      unfold T at z;split at z <;> omega
    exact GuardImpostor.check p c l (Nat.dvd_trans (Nat.pow_dvd_pow 3 (by omega)) g) h

-- If the second post-ascent input is odd, its even sibling exceeds
-- the largest value attainable at the available earlier clocks.
theorem nextOdd {a k y i t : Nat} (p : 1<a) (c : 2^k ∣ a+1)
    (l : y<a) (g : 3^i ∣ a-1) (time : t≤k+2) (clock : i≤k+2)
    (v : run a k%4=2) (unit : run a k%3=2)
    (big : 2*a≤run a k) : run y i ≠ run a t := by
  have even : run a k%2=0 := by omega
  by_cases r : t≤k+1
  · exact firstEven p c l g r even unit big
  have w : 2*run a (k+1)=run a k := by rw [run];simp [T,even];omega
  have o : run a (k+1)%2=1 := by omega
  rw [show t=k+1+1 by omega,run]
  intro z
  cases i with
  | zero => unfold T at z;rw [run] at z;split at z <;> omega
  | succ i =>
    have u := prior c l (show i≤k+1 by omega)
    have e : run y i=run a (k+1) := by
      rw [run] at z
      unfold T at z;split at z <;> split at z <;> omega
    exact firstEven p c l (Nat.dvd_trans (Nat.pow_dvd_pow 3 (by omega)) g)
      (Nat.le_refl _) even unit big e

theorem sharp {a h q : Nat} (p : 1<a) (e : a+1=2^(h+2)*q)
    (o : q%2=1) (g : 3^(h+4) ∣ a-1) :
    Check a (h+3) ∧ (Check a (h+4) ↔ 3^(h+1)*q%4=1) := by
  have c : 2^(h+2) ∣ a+1 := ⟨q,e⟩
  have n : run a (h+2)+1=3*(3^(h+1)*q) := by
    rw [RiseClock.climb e, show (3:Nat)^(h+2)=3*3^(h+1) by rw [Nat.pow_succ'],Nat.mul_assoc]
  have r : (3^(h+1)*q)%2=1 := by
    have aux (j : Nat) : (3^j*q)%2=1 := by
      induction j with
      | zero => simpa using o
      | succ j ih => rw [Nat.pow_succ',Nat.mul_assoc];omega
    exact aux _
  have big : 2*a≤run a (h+2) := by
    have u := Nat.mul_le_mul_right q (Nat.pow_le_pow_left (by decide : 2≤3) h)
    have z := RiseClock.climb e
    rw [Nat.pow_add,show 3^2=9 by decide,Nat.mul_comm _ 9,Nat.mul_assoc] at z
    rw [Nat.pow_add,show 2^2=4 by decide,Nat.mul_comm _ 4,Nat.mul_assoc] at e
    omega
  constructor
  · intro y l _ i b t d
    exact firstEven p c l (Nat.dvd_trans (Nat.pow_dvd_pow 3 (by omega)) g) d
      (by omega) (by omega) big
  · constructor
    · intro s
      by_cases m : 3^(h+1)*q%4=1
      · exact m
      · exact False.elim ((RiseClock.reject (h:=h) (by decide : 0<1) e RiseClock.short
          (by rw [show (2:Nat)^2=4 by decide];omega)).2 s)
    · intro u y l _ i b t d
      exact nextOdd p c l (Nat.dvd_trans (Nat.pow_dvd_pow 3 b) g)
        d b (by omega) (by omega) big
#print axioms firstEven
#print axioms nextOdd
#print axioms sharp
end RiseExact
