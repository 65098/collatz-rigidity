import FluxExcursion
namespace FluxDescent
open Finset Classical CrossScale Clock24 FluxExcursion
noncomputable section

def price (b s : ℕ) := 5^s*4^(b-s)
def slow (b : ℕ) := (Ico 1 (1+2^b)).filter fun z => 11*b ≤ 20*odds z b

theorem pair (z t : ℕ) : price (t+1) (odds z (t+1)) + price (t+1) (odds (z+2^t) (t+1)) =
    9*price t (odds z t) := by
  have a := Competition.oddsBound z t
  rcases branches z t with ⟨u,v⟩|⟨u,v⟩ <;>
    simp only [u,v,price,Nat.add_sub_add_right,show t+1-odds z t=t-odds z t+1 by omega,
      pow_succ] <;> ring

theorem block (t m : ℕ) :
    ∑ i ∈ range (2^t), price t (odds (m+i) t) = 9^t := by
  induction t with
  | zero => simp [price,odds]
  | succ t ih =>
    rw [pow_succ,mul_two,sum_range_add,←sum_add_distrib,pow_succ',←ih,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [add_comm (2^t),←add_assoc]
    exact pair ..

theorem expensive {b s : ℕ} (q : s ≤ b) (h : 11*b ≤ 20*s) :
    113^b ≤ 25^b*price b s := by
  apply le_of_not_gt
  intro bad
  have a := Nat.pow_lt_pow_left bad (by decide : (20:ℕ) ≠ 0)
  have u : 5^(11*b)*4^(9*b) ≤ (price b s)^20 := by
    let j := 20*s-11*b
    have e : s*20 = 11*b+j := by unfold j;omega
    have f : 9*b = j+(b-s)*20 := by unfold j;omega
    unfold price
    rw [mul_pow,←pow_mul,←pow_mul,e,f,pow_add,pow_add,←mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) j))
  apply a.not_ge
  rw [mul_pow,←pow_mul,←pow_mul 25,mul_comm b 20,pow_mul,pow_mul 25]
  apply le_trans _ (Nat.mul_le_mul_left _ u)
  rw [pow_mul,pow_mul,←mul_pow,←mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

theorem tail (b : ℕ) : 113^b*(slow b).card ≤ 225^b := by
  have a : ∑ z ∈ Ico 1 (1+2^b), price b (odds z b) = 9^b := by
    rw [sum_Ico_eq_sum_range]
    simpa using block b 1
  rw [show (225:ℕ)=25*9 by decide,mul_pow,←a,mul_sum,mul_comm (113^b),←smul_eq_mul,←sum_const]
  unfold slow
  rw [sum_filter]
  apply sum_le_sum
  intro z _
  split
  · exact expensive (Competition.oddsBound ..) (by assumption)
  exact Nat.zero_le _

theorem small {A b : ℕ} (w : 225*A ≤ b) : A*(slow b).card ≤ 2^b := by
  have r (i : ℕ) : (225+i)*225^i ≤ 225*226^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,pow_succ]
      linarith only [Nat.mul_le_mul_right 226 ih,Nat.zero_le (i*225^i)]
  have h : A*225^b ≤ 226^b := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 225)
    linarith only [r b,Nat.mul_le_mul_right (225^b) w,Nat.zero_le (225^b)]
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 113^b)
  rw [mul_left_comm,←mul_pow]
  exact (Nat.mul_le_mul_left A (tail b)).trans h

theorem down {b z : ℕ} (p : z ∈ Ico 1 (1+2^b)) (q : z ∉ slow b) :
    run z b ≤ 2^(b-b/8+1) := by
  have u : 20*odds z b < 11*b := lt_of_not_ge fun v => q (mem_filter.mpr ⟨p,v⟩)
  have r : 3^odds z b ≤ 2^(b-b/8) := by
    by_contra! h
    have a := Nat.pow_lt_pow_left h (by decide : (40:ℕ) ≠ 0)
    rw [←pow_mul,←pow_mul] at a
    apply a.not_ge
    apply (Nat.pow_le_pow_right (by decide : 0<3)
      (by omega : odds z b*40 ≤ 22*b)).trans
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0<2)
      (by omega : 35*b ≤ (b-b/8)*40))
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have e := (mem_Ico.mp p).2
  have w := Nat.mul_le_mul r (show z+2^b ≤ 2*2^b by omega)
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos b)
  rw [pow_succ]
  linarith only [w,IslandPortRatioFutureDrop.affine z b,Nat.zero_le (3^odds z b)]
#print axioms small
#print axioms down
end
end FluxDescent
