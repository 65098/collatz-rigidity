import StreamPush
namespace StreamClock
open Finset Classical CrossScale Clock24 GuardClockTail IslandPortRatioFutureTail
noncomputable section
variable {d m t b x : ℕ}

def low (d m : ℕ) := 2^(d-20*m)
def high (d m : ℕ) := 2^(d+20*m+1)
def shell (b : ℕ) := Ico (2^b) (2^(b+1))

theorem grow (x t : ℕ) : run x t ≤ 2^t*x ∧ x ≤ 2^t*run x t := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    have f : T (run x t) ≤ 2*run x t ∧ run x t ≤ 2*T (run x t) := by unfold T;split <;> omega
    rw [run,pow_succ]
    constructor
    · linarith only [f.1,ih.1]
    linarith only [Nat.mul_le_mul_left (2^t) f.2,ih.2]

theorem logarithm (u : x ∈ shell b) : x.log2=b := by
  obtain ⟨v,w⟩ := mem_Ico.mp u
  have h := (Nat.two_pow_pos _).trans_le v
  have g := (Nat.le_log2 h.ne').mpr v
  have e := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp ((Nat.log2_self_le h.ne').trans_lt w)
  omega

theorem row (p : 0<x) : x ∈ shell x.log2 := mem_Ico.mpr ⟨Nat.log2_self_le p.ne',Nat.lt_log2_self⟩

theorem span (a : x ∈ shell d) (w : t ≤ 20*m) (r : 20*m ≤ d) :
    low d m ≤ run x t ∧ run x t < high d m := by
  obtain ⟨u,v⟩ := mem_Ico.mp a
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) w
  obtain ⟨l,g⟩ := grow x t
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (20*m))
    rw [low,←pow_add,Nat.add_sub_of_le r]
    exact (u.trans g).trans (Nat.mul_le_mul_right _ h)
  unfold high
  rw [show d+20*m+1=20*m+(d+1) by omega,pow_add]
  exact l.trans_lt ((Nat.mul_le_mul_right x h).trans_lt (Nat.mul_lt_mul_of_pos_left v (Nat.two_pow_pos _)))

theorem radiusBound (m : ℕ) : Real.log (2^(4*m):ℕ) ≤ 4*(m:ℝ) := by
  push_cast
  rw [Real.log_pow]
  push_cast
  exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])

theorem early (a : x ∈ shell d) (e : x ∉ bad (d+1) (20*m) (2^(4*m))) : m ≤ odds x (20*m) := by
  have w : |dev x (20*m)| ≤ radius (20*m) (2^(4*m)) :=
    le_of_not_gt fun f => e (mem_filter.mpr ⟨mem_range.mpr (mem_Ico.mp a).2,f⟩)
  have j : radius (20*m) (2^(4*m)) ≤ 18*(m:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    push_cast
    have g := radiusBound m
    push_cast at g
    exact ⟨by positivity,by nlinarith [Nat.cast_nonneg (α:=ℝ) m]⟩
  have l := (abs_le.mp (w.trans j)).1
  unfold dev at l
  push_cast at l
  exact_mod_cast (show (m:ℝ) ≤ odds x (20*m) by linarith)

theorem late (a : x ∈ shell b) (e : x ∉ bad (b+1) (2000*m) (2^(4*m))) :
    odds x (2000*m) ≤ 1100*m := by
  have w : |dev x (2000*m)| ≤ radius (2000*m) (2^(4*m)) :=
    le_of_not_gt fun f => e (mem_filter.mpr ⟨mem_range.mpr (mem_Ico.mp a).2,f⟩)
  have j : radius (2000*m) (2^(4*m)) ≤ 200*(m:ℝ) := by
    apply Real.sqrt_le_iff.mpr
    push_cast
    have g := radiusBound m
    push_cast at g
    exact ⟨by positivity,by nlinarith [Nat.cast_nonneg (α:=ℝ) m]⟩
  have l := (abs_le.mp (w.trans j)).2
  unfold dev at l
  push_cast at l
  exact_mod_cast (show (odds x (2000*m):ℝ) ≤ 1100*m by linarith)

theorem drop (p : 1≤m) (r : 5000*m ≤ d) (a : x < high d m)
    (e : odds x (2000*m) ≤ 1100*m) : run x (2000*m) < low d m := by
  have h : 3^odds x (2000*m) ≤ 2^(1760*m) := by
    apply (Nat.pow_le_pow_right (by decide) e).trans
    rw [show 1100*m=5*(220*m) by omega,show 1760*m=8*(220*m) by omega,pow_mul 3 5,pow_mul 2 8]
    exact Nat.pow_le_pow_left (by decide : 3^5 ≤ 2^8) _
  have u : 2^(2000*m) ≤ high d m := Nat.pow_le_pow_right (by decide) (by omega)
  have v : x+2^(2000*m) < 2^(d+20*m+1+1) := by rw [pow_succ];unfold high at *;omega
  apply Nat.lt_of_mul_lt_mul_left (a:=2^(2000*m))
  apply lt_of_le_of_lt ((Nat.le_add_right ..).trans (IslandPortRatioFutureDrop.affine ..))
  apply lt_of_lt_of_le ((Nat.mul_le_mul_right _ h).trans_lt (Nat.mul_lt_mul_of_pos_left v (Nat.two_pow_pos _)))
  rw [low,←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)
#print axioms drop
end
end StreamClock
