import FluxCertificate
namespace FluxExcursion
open Finset Classical CrossScale Clock24
noncomputable section

def reaches (A z t : ℕ) := ∃ i ≤ t, A*2^i ≤ 3^(odds z i)
def stake (A z t : ℕ) := if reaches A z t then A*2^t else 3^odds z t

theorem shift (A z t : ℕ) : reaches A (z+2^t) t ↔ reaches A z t := by
  have f (i) (u : i ≤ t) : odds (z+2^t) i = odds z i := by
    have e := (DeepFork.shadow z (2^(t-i)) i).1
    rw [←pow_add,Nat.add_sub_of_le u] at e
    exact e
  constructor <;> rintro ⟨i,h,p⟩ <;> exact ⟨i,h,by simpa only [f i h] using p⟩

theorem branches (z t : ℕ) :
    (odds z (t+1) = odds z t ∧ odds (z+2^t) (t+1) = odds z t+1) ∨
    (odds z (t+1) = odds z t+1 ∧ odds (z+2^t) (t+1) = odds z t) := by
  have u := DeepFork.shadow z 1 t
  rw [mul_one,mul_one] at u
  have r : 3^odds z t%2=1 := by rw [Nat.pow_mod];simp
  rw [odds,odds.eq_2 _ t,u.1,u.2]
  omega

theorem pair (A z t : ℕ) :
    stake A z (t+1) + stake A (z+2^t) (t+1) ≤ 4*stake A z t := by
  have step (x) (h : reaches A x t) : reaches A x (t+1) := by
    obtain ⟨i,p,q⟩ := h
    exact ⟨i,by omega,q⟩
  by_cases h : reaches A z t
  · simp only [stake,if_pos h,if_pos (step z h),if_pos (step _ ((shift ..).mpr h)),pow_succ]
    exact le_of_eq (by ring)
  have u (x) (p : ¬reaches A x t) : stake A x (t+1) ≤ 3^odds x (t+1) := by
    unfold stake
    split
    · rename_i a
      obtain ⟨i,I,D⟩ := a
      have : i = t+1 := by by_contra e; exact p ⟨i,by omega,D⟩
      subst i
      exact D
    exact le_rfl
  apply (Nat.add_le_add (u z h) (u _ (mt (shift ..).mp h))).trans
  rw [stake,if_neg h]
  rcases branches z t with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b,pow_succ] <;> omega

theorem block (A t m : ℕ) :
    ∑ i ∈ range (2^t), stake A (m+i) t ≤ 2^t*2^t := by
  induction t with
  | zero =>
    simp [stake,reaches,odds]
    split <;> omega
  | succ t ih =>
    rw [pow_succ,mul_two,sum_range_add,←sum_add_distrib]
    apply (sum_le_sum (fun i _ => show stake A (m+i) (t+1) + stake A (m+(2^t+i)) (t+1) ≤
      4*stake A (m+i) t by rw [add_comm (2^t),←add_assoc]; exact pair ..)).trans
    rw [←mul_sum]
    linarith only [ih]

def peaks (A b : ℕ) := (Ico 1 (1+2^b)).filter fun z => reaches A z b

theorem maximal (A b : ℕ) : A*(peaks A b).card ≤ 2^b := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos b)
  rw [mul_comm A,mul_assoc,←smul_eq_mul,←sum_const]
  have y : ∑ z ∈ Ico 1 (1+2^b), stake A z b ≤ 2^b*2^b := by
    rw [sum_Ico_eq_sum_range]
    simpa using block A b 1
  apply le_trans _ y
  unfold peaks
  rw [sum_filter]
  apply sum_le_sum
  intro z _
  unfold stake
  split <;> simp

theorem safePath {A b z i : ℕ} (p : z ∈ Ico 1 (1+2^b)) (q : z ∉ peaks A b) (u : i ≤ b) :
    run z i ≤ 2*A*2^b := by
  have h : 3^odds z i < A*2^i :=
    lt_of_not_ge fun w => q (mem_filter.mpr ⟨p,i,u,w⟩)
  have l := (mem_Ico.mp p).2
  have r := Nat.pow_le_pow_right (by decide : 0<2) u
  have w := Nat.mul_le_mul h.le (show z+2^i ≤ 2*2^b by omega)
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos i)
  linarith only [w,IslandPortRatioFutureDrop.affine z i,Nat.zero_le (3^odds z i)]
#print axioms maximal
end
end FluxExcursion
