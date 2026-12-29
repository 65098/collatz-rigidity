import PooledSites

namespace StoppedVariance
open Finset Clock24 CentralSupport Classical
noncomputable section

def breach (R x t : ℕ) := ∃ i ≤ t, R ≤ delta i (odds x i)
def price (R x t : ℕ) := if breach R x t then R*R else cost t (odds x t)

theorem shift (R x t : ℕ) : breach R (x+2^t) t ↔ breach R x t := by
  have f (i) (u : i ≤ t) : odds (x+2^t) i = odds x i := by
    have e := (DeepFork.shadow x (2^(t-i)) i).1
    rw [←pow_add,Nat.add_sub_of_le u] at e
    exact e
  constructor <;> rintro ⟨i,h,p⟩ <;> exact ⟨i,h,by simpa only [f i h] using p⟩

theorem pair (R x t : ℕ) :
    price R x (t+1) + price R (x+2^t) (t+1) ≤ 2*price R x t + 2 := by
  have step (z) (h : breach R z t) : breach R z (t+1) := by
    obtain ⟨i,p,q⟩ := h
    exact ⟨i,by omega,q⟩
  by_cases h : breach R x t
  · simp only [price,if_pos h,if_pos (step x h),if_pos (step _ ((shift ..).mpr h))]
    omega
  have u (z) (p : ¬breach R z t) : price R z (t+1) ≤ cost (t+1) (odds z (t+1)) := by
    unfold price
    split
    · rename_i a
      obtain ⟨i,I,D⟩ := a
      have : i = t+1 := by by_contra e; exact p ⟨i,by omega,D⟩
      subst i
      exact Nat.mul_le_mul D D
    exact le_rfl
  apply (Nat.add_le_add (u x h) (u _ (mt (shift ..).mp h))).trans
  rw [CentralSupport.pair,show price R x t = _ from if_neg h]

theorem block (R t m : ℕ) :
    ∑ i ∈ range (2^t), price R (m+i) t ≤ t*2^t := by
  induction t with
  | zero =>
    by_cases h : R=0
    · simp [price,h,cost,delta,odds]
    have e : ¬breach R m 0 := by simp [breach,delta,odds];omega
    simp [price,e,cost,delta,odds]
  | succ t ih =>
    rw [pow_succ,mul_two,sum_range_add,←sum_add_distrib]
    apply (sum_le_sum (fun i _ => show price R (m+i) (t+1) + price R (m+(2^t+i)) (t+1) ≤
      2*price R (m+i) t+2 by rw [add_comm (2^t),←add_assoc]; exact pair ..)).trans
    rw [sum_add_distrib,←mul_sum,sum_const,card_range,smul_eq_mul]
    linarith

theorem full (R d t m : ℕ) (h : t ≤ d) :
    ∑ i ∈ range (2^d), price R (m+i) t ≤ t*2^d := by
  induction d,h using Nat.le_induction generalizing m with
  | base => exact block ..
  | succ d h ih =>
    rw [pow_succ,mul_two,sum_range_add,mul_add]
    simp only [←Nat.add_assoc]
    exact Nat.add_le_add (ih m) (ih (m+2^d))

theorem maximal (R d t m : ℕ) (h : t ≤ d) :
    ((Ico m (m+2^d)).filter fun x => breach R x t).card*(R*R) ≤ t*2^d := by
  rw [←smul_eq_mul,←sum_const,sum_filter]
  have e : ∑ x ∈ Ico m (m+2^d), price R x t ≤ t*2^d := by
    rw [sum_Ico_eq_sum_range]
    simpa using full R d t m h
  apply le_trans _ e
  apply sum_le_sum
  intro x _
  unfold price
  split <;> omega
#print axioms maximal
end
end StoppedVariance
