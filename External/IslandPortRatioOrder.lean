-- Lean 4.30.0-rc2. Deep consecutive congruences at an odd step.
import IslandPortRatioReduced
namespace IslandPortRatioOrder
open IslandPortRatioReduced CrossScale Clock24
theorem cancel {a b : ℤ} (o : b%2=1) (k : ℕ) (p : 2^k ∣ a*b) : 2^k ∣ a := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [pow_succ'] at p ⊢
    have e : 2 ∣ a*b := dvd_trans (dvd_mul_right ..) p
    have u : 2 ∣ a := by
      rw [Int.dvd_iff_emod_eq_zero,Int.mul_emod,o,mul_one,Int.emod_emod] at e
      exact Int.dvd_iff_emod_eq_zero.mpr e
    obtain ⟨c,rfl⟩ := u
    rw [mul_assoc,mul_dvd_mul_iff_left (by decide : (2:ℤ)≠0)] at p
    exact mul_dvd_mul_left _ (ih p)
theorem mod4 (n : ℕ) : ((3:ℤ)^2)^n%4=1 := by
  have := (show (3:ℤ)^2 ≡ 1 [ZMOD 4] by decide).pow n
  rw [one_pow] at this; exact this
theorem mod16 (n : ℕ) : ((3:ℤ)^4)^n%16=1 := by
  have := (show (3:ℤ)^4 ≡ 1 [ZMOD 16] by decide).pow n
  rw [one_pow] at this; exact this
theorem order (k q : ℕ) (p : (2:ℤ)^(k+2) ∣ 3^q-1) : 2^k ∣ q := by
  induction k generalizing q with
  | zero => simp
  | succ k ih =>
    have r : (4:ℤ)∣3^q-1 := dvd_trans (pow_dvd_pow 2 (by omega : 2≤k+1+2)) p
    have u : 2∣q := by
      by_contra e
      have v : q=q/2*2+1 := by omega
      rw [v,pow_succ,mul_comm (q/2),pow_mul,Int.dvd_iff_emod_eq_zero,Int.sub_emod,
        Int.mul_emod,mod4] at r
      norm_num at r
    obtain ⟨m,rfl⟩ := u
    rw [pow_succ']
    apply mul_dvd_mul_left
    cases k with
    | zero => simp
    | succ k =>
      have f : (16:ℤ)∣3^(2*m)-1 :=
        dvd_trans (pow_dvd_pow 2 (by omega : 4≤k+1+1+2)) p
      have t : 2∣m := by
        by_contra e
        have v : 2*m=4*(m/2)+2 := by omega
        rw [v,pow_add,pow_mul,Int.dvd_iff_emod_eq_zero,Int.sub_emod,
          Int.mul_emod,mod16] at f
        norm_num at f
      have b : (3:ℤ)^m%4=1 := by
        obtain ⟨n,rfl⟩ := t
        rw [pow_mul,mod4]
      let c := ((3:ℤ)^m+1)/2
      have o : c%2=1 := by unfold c;omega
      have z : (3:ℤ)^m+1=2*c := by unfold c;omega
      apply ih
      apply cancel o
      rw [show k+1+1+2=k+1+2+1 by omega,pow_succ',mul_comm 2 m,pow_mul,
         show ((3:ℤ)^m)^2-1=(3^m-1)*(3^m+1) by ring,z,mul_left_comm,mul_dvd_mul_iff_left (by decide : (2:ℤ)≠0)] at p
      exact p

theorem parity {x t : ℕ} (p : 2 ∣ diff x t) : run x t%2=run (x+1) t%2 := by
  have m (i : ℕ) : (3:ℤ)^i%2=1 := by
    have := (show (3:ℤ) ≡ 1 [ZMOD 2] by decide).pow i
    rw [one_pow] at this;exact this
  rw [diff,Int.dvd_iff_emod_eq_zero,Int.sub_emod,Int.mul_emod,Int.mul_emod (3^_),
      m,m,one_mul,one_mul] at p
  omega
theorem recur {x t : ℕ} (a : run x t%2=1) (b : run (x+1) t%2=1) :
    2*diff x (t+1) = 3*diff x t+
      (3^(odds (x+1) t-odds x t)-3^(odds x t-odds (x+1) t)) := by
  have u (y : ℕ) (e : y%2=1) : 2*(T y:ℤ)=3*y+1 := by unfold T;split <;> omega
  unfold diff
  rw [odds,odds,a,b,Nat.add_sub_add_right,Nat.add_sub_add_right,run,run,
      mul_sub,mul_left_comm 2,mul_left_comm 2,u _ a,u _ b]
  ring

theorem force {x t k : ℕ} (l : (2:ℤ)^(k+2) ∣ diff x t)
    (r : (2:ℤ)^(k+1) ∣ diff x (t+1)) (a : run x t%2=1) :
    2^k ∣ gap x t := by
  have e : (2:ℤ) ∣ diff x t := dvd_trans (dvd_pow_self _ (by omega : k+2≠0)) l
  have b := (parity e).symm.trans a
  have u : (2:ℤ)^(k+2) ∣ 2*diff x (t+1) := by
    rw [pow_succ']; exact mul_dvd_mul_left 2 r
  rw [recur a b] at u
  have f := (dvd_add_right (dvd_mul_of_dvd_right l 3)).mp u
  apply order
  unfold gap
  rcases le_total (odds x t) (odds (x+1) t) with h|h
  · rw [Nat.sub_eq_zero_of_le h,pow_zero] at f
    rwa [Nat.sub_eq_zero_of_le h,add_zero]
  rw [Nat.sub_eq_zero_of_le h,pow_zero] at f
  rw [Nat.sub_eq_zero_of_le h,zero_add,← neg_sub]
  exact dvd_neg.mpr f

theorem peel {x t k : ℕ} (l : (2:ℤ)^(k+2) ∣ diff x t)
    (r : (2:ℤ)^(k+1) ∣ diff x (t+1)) (p : 0 < gap x t) (s : gap x t < 2^k) :
    run x t%2=0 ∧ run (x+1) t%2=0 := by
  have e := parity (dvd_trans (dvd_pow_self _ (by omega : k+2≠0)) l)
  have n : run x t%2≠1 := fun h => s.not_ge (Nat.le_of_dvd p (force l r h))
  omega
#print axioms peel
#print axioms force
end IslandPortRatioOrder
