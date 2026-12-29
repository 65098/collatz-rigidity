import ResidueReverse
namespace FuseState
open Finset Classical
noncomputable section

abbrev State := ℕ × ℤ

/-- Coordinates encode Y = 3^h X + c. The first coordinate counts
    the excess of odd steps on the second track. -/
def lo (w : State) : State :=
  if w.2 % 2 = 0 then (w.1, w.2/2) else (w.1+1, (3*w.2+1)/2)

def hi (w : State) : State :=
  if w.2 % 2 = 0 then (w.1,(3*w.2+1-3^w.1)/2)
  else if w.1 = 0 then (1,(1-3*w.2)/2)
  else (w.1-1,(w.2-3^(w.1-1))/2)

variable {h i : ℕ} {c : ℤ}
def level (h : ℕ) (c : ℤ) (i : ℕ) :=
  (2:ℤ)^i ∣ c ∧ (2:ℤ)^i ∣ 3^h-1

def levels (h : ℕ) (c : ℤ) := (range (2*h+1)).filter (level h c)
def depth (h : ℕ) (c : ℤ) := (levels h c).sup id

theorem mem (h : ℕ) (c : ℤ) : depth h c ∈ levels h c := by
  have p : 0 ∈ levels h c := by simp [levels,level]
  obtain ⟨x,v,e⟩ := exists_mem_eq_sup (s:=levels h c) ⟨0,p⟩ id
  unfold depth
  rw [e]
  exact v

theorem le (h : ℕ) (c : ℤ) : depth h c ≤ 2*h :=
  Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (mem h c)).1)

theorem good (h : ℕ) (c : ℤ) : level h c (depth h c) := (mem_filter.mp (mem h c)).2

theorem below (h : ℕ) (c : ℤ) (u : i ≤ depth h c) : level h c i := by
  have v := good h c
  exact ⟨dvd_trans (pow_dvd_pow _ u) v.1,dvd_trans (pow_dvd_pow _ u) v.2⟩

theorem cap (p : 0 < h) (u : level h c i) : i ≤ depth h c := by
  have b : i ≤ 2*h := by
    have r : (1:ℤ) < 3^h := one_lt_pow₀ (by norm_num) p.ne'
    have v := Int.le_of_dvd (show 0 < (3:ℤ)^h-1 by omega) u.2
    have j : (3:ℤ)^h ≤ 2^(2*h) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by decide) (by decide) _
    exact (pow_le_pow_iff_right₀ (by decide : (1:ℤ)<2)).mp (by omega)
  exact le_sup (f:=id) (mem_filter.mpr ⟨mem_range.mpr (by omega),u⟩ : i ∈ levels h c)

theorem parity (h : ℕ) : (3:ℤ)^h%2=1 := by
  induction h with
  | zero => decide
  | succ h ih => rw [pow_succ];omega

theorem fall (p : 0 < h) (u : c%2=0) :
    depth h (c/2)+depth h ((3*c+1-3^h)/2)+1 ≤ 2*depth h c := by
  let a := depth h (c/2)
  let b := depth h ((3*c+1-3^h)/2)
  let d := depth h c
  have e := parity h
  have f : a ≤ d := cap p ⟨by
    obtain ⟨w,q⟩ := (good h (c/2)).1
    exact ⟨2*w,by rw [mul_left_comm,←q];omega⟩,(good h (c/2)).2⟩
  have g : min a b < d := by
    have l : level h c (min a b+1) := by
      obtain ⟨x,r⟩ := (below h (c/2) (min_le_left a b)).1
      obtain ⟨y,t⟩ := (below h ((3*c+1-3^h)/2) (min_le_right a b)).1
      have w : c = 2^(min a b+1)*x := by rw [pow_succ,mul_comm _ (2:ℤ),mul_assoc,←r];omega
      have v : 3*c+1-3^h = 2^(min a b+1)*y := by rw [pow_succ,mul_comm _ (2:ℤ),mul_assoc,←t];omega
      exact ⟨⟨x,w⟩,⟨3*x-y,by rw [mul_sub,mul_left_comm _ (3:ℤ),←w,←v];omega⟩⟩
    exact cap p l
  have j : b ≤ d := by
    by_contra! z
    obtain ⟨y,t⟩ := (below h ((3*c+1-3^h)/2) (show d+1 ≤ b by omega)).1
    have r' : (2:ℤ)^(d+1) ∣ 3^h-1 := dvd_trans (pow_dvd_pow _ (show d+1 ≤ b by omega)) (good h ((3*c+1-3^h)/2)).2
    have t' : (2:ℤ)^(d+1) ∣ 3*c+1-3^h := ⟨2*y,by rw [mul_left_comm,←t];omega⟩
    have q : (2:ℤ)^(d+1) ∣ 3*c := by
      convert dvd_add t' r' using 1;ring
    have y' : (2:ℤ)^(d+1) ∣ c := by
      have cop : IsCoprime ((2:ℤ)^(d+1)) 3 := (show IsCoprime (2:ℤ) 3 from ⟨-1,1,by decide⟩).pow_left
      exact cop.dvd_of_dvd_mul_left q
    exact (Nat.lt_irrefl d) (cap p (i:=d+1) (c:=c) ⟨y',r'⟩)
  change a+b+1 ≤ 2*d
  omega
end
end FuseState
