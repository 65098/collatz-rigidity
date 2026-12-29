import Proofs.SummitUniversal

namespace SummitOrbitCost
open Clock24 CrossScale GuardSwitch SummitUniversal

theorem cost {a N k j t : Nat} (c : Check a N) (l : k+j≤N) (r : t≤N)
    (p : 3^(k+1) ∣ 2^j*run a t+1) :
    3^k*(a+1) ≤ 2^k*(2^j*run a t+1) := by
  obtain ⟨q,e⟩ := p
  obtain ⟨_,u,v,_,_,h⟩ := route e
  have low : a≤source k q := Nat.le_of_not_gt fun b => c _ b u _ l _ r h
  apply Nat.le_trans (Nat.mul_le_mul_left (3^k) (Nat.succ_le_succ low))
  rw [Nat.succ_eq_add_one,v,Nat.mul_left_comm,e,Nat.pow_succ,Nat.mul_assoc (3^k)]
  exact Nat.le_refl _

theorem height (a t : Nat) :
    2^(odds a t)*(run a t+1) ≤ 3^(odds a t)*(a+1) := by
  obtain ⟨s,h,e,d,g⟩ := GuardImpostor.cap a t
  rw [← e]
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos h)
  rw [← Nat.mul_assoc,← Nat.pow_add,Nat.add_comm h,d,Nat.mul_left_comm (2^h) (3^s)]
  apply Nat.le_trans g
  apply Nat.mul_le_mul_left
  rw [Nat.mul_add,Nat.mul_one]
  exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos h)) (Nat.le_refl _)

/-- Keep the correction from 2^j*x+1 instead of rounding it up to 2^j*(x+1). -/
theorem product {a N k j t : Nat} (c : Check a N) (l : k+j≤N) (r : t≤N)
    (p : 3^(k+1) ∣ 2^j*run a t+1) :
    2^t*(3^k*(a+1)) + 2^(t+k)*(2^j-1) ≤
      2^(k+j)*(3^(odds a t)*(a+2^(t-odds a t))) := by
  obtain ⟨s,h,e,d,g⟩ := GuardImpostor.cap a t
  rw [← e,show t-s=h by omega]
  apply Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ (cost c l r p)) (Nat.le_refl _))
  rw [Nat.pow_add,← Nat.mul_assoc (2^t),← Nat.mul_add,
    show 2^j*run a t+1+(2^j-1)=2^j*(run a t+1) by
      rw [Nat.mul_add,Nat.mul_one];have := Nat.two_pow_pos j;omega]
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ g)
  exact Nat.le_of_eq (by rw [Nat.pow_add];ac_rfl)

theorem powerBound {a N k j t : Nat} (c : Check a N) (l : k+j≤N) (r : t≤N)
    (p : 3^(k+1) ∣ 2^j*run a t+1) (b : odds a t≤k) :
    3^(k-odds a t) ≤ 2^(k-odds a t+j) := by
  let s := odds a t
  have h := Nat.mul_le_mul_left (2^s) (cost c l r p)
  have q : 2^j*run a t+1 ≤ 2^j*(run a t+1) := by
    rw [Nat.mul_add,Nat.mul_one];have := Nat.two_pow_pos j;omega
  have g := Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ q))
  rw [Nat.mul_left_comm (2^s) (2^k),Nat.mul_left_comm (2^s) (2^j)] at g
  have w := Nat.le_trans g (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (height a t)))
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos s)
  apply Nat.le_of_mul_le_mul_left _ (show 0<3^s from Nat.pow_pos (by decide))
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos a)
  change 3^s*(2^s*3^(k-s))*(a+1) ≤ 3^s*(2^s*2^(k-s+j))*(a+1)
  rw [Nat.mul_left_comm (3^s) (2^s),← Nat.pow_add,Nat.add_sub_of_le b,
      ← Nat.pow_add,← Nat.add_assoc s,Nat.add_sub_of_le b,Nat.pow_add]
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl : 2^s*3^k*(a+1)=2^s*(3^k*(a+1))))
    (Nat.le_trans w (Nat.le_of_eq (by unfold s;ac_rfl)))

theorem lower {a N k j t : Nat} (c : Check a N) (l : k+j≤N) (r : t≤N)
    (p : 3^(k+1) ∣ 2^j*run a t+1) (b : odds a t<k) :
    31*(k-odds a t)<53*j := by
  have h := Nat.pow_lt_pow_left (by decide : (2:Nat)^84<3^53)
    (show k-odds a t≠0 by omega)
  have w := Nat.pow_le_pow_left (powerBound c l r p (Nat.le_of_lt b)) 53
  rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm 53] at h
  rw [← Nat.pow_mul,← Nat.pow_mul] at w
  have z := SummitGap.exp (by decide) (Nat.lt_of_lt_of_le h w)
  omega

/-- If the initial root absorbs the even-step correction within a factor
of two, the exponent bound charges one bit per even step after the first. -/
theorem evenLower {a N k j t : Nat} (c : Check a N) (l : k+j≤N) (r : t≤N)
    (p : 3^(k+1) ∣ 2^j*run a t+1) (b : odds a t<k)
    (room : 2^(t-odds a t)≤a+2) :
    31*(k-odds a t)+53*(t-odds a t)<53*(j+1) := by
  let s := odds a t
  have h := Nat.le_trans (Nat.le_add_right _ _) (product c l r p)
  have q := Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (show a+2^(t-odds a t)≤2*(a+1) by omega)))
  have v : 2^t*3^(k-s)≤2^(k+j+1) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<3^s from Nat.pow_pos (by decide))
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos a)
    rw [Nat.mul_left_comm (3^s) (2^t),← Nat.pow_add,Nat.add_sub_of_le (Nat.le_of_lt b),
      Nat.mul_assoc (2^t),Nat.pow_succ]
    exact Nat.le_trans q (Nat.le_of_eq (by unfold s;rw [Nat.succ_eq_add_one];ac_rfl))
  have z := Nat.pow_lt_pow_left (by decide : (2:Nat)^84<3^53) (show k-s≠0 by unfold s;omega)
  have f := Nat.pow_le_pow_left v 53
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul] at f
  rw [← Nat.pow_mul,← Nat.pow_mul,Nat.mul_comm 53] at z
  have w := Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_left z (Nat.two_pow_pos (t*53))) f
  rw [← Nat.pow_add] at w
  have := SummitGap.exp (by decide) w
  obtain ⟨_,_,eq,add,_⟩ := GuardImpostor.cap a t
  unfold s at *
  omega

end SummitOrbitCost
