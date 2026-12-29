import RootGap

namespace BalanceChain
open UnitWord Finset

def H (j : ℕ) := Nat.clog 2 (3^j)

theorem lo (j : ℕ) : 3^j ≤ 2^H j := Nat.le_pow_clog (by decide) _

theorem hi (j : ℕ) : 2^H j < 2*3^j := by
  by_cases z : j = 0
  · simp [z,H,Nat.clog_one_right]
  have t := one_lt_pow₀ (by decide : 1 < (3:ℕ)) z
  have a : 0 < H j := Nat.clog_pos (by decide) t
  have b : 2^(H j - 1) < 3^j := Nat.pow_pred_clog_lt_self (by decide) t
  rw [show H j = H j - 1 + 1 by omega,pow_succ]
  omega

theorem bounds {j : ℕ} (p : 0<j) : 3^j+1 ≤ 2^H j ∧ 2^H j < 2*3^j := by
  have a : 0 < H j := Nat.clog_pos (by decide) (one_lt_pow₀ (by decide) p.ne')
  have b := dvd_pow_self 2 a.ne'
  have c : 3^j % 2 = 1 := by rw [Nat.pow_mod]; simp
  have := lo j
  exact ⟨by omega,hi j⟩

theorem delta (j : ℕ) : H j < H (j+1) ∧ H (j+1) ≤ H j + 2 := by
  constructor
  · apply (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
    rw [pow_succ]
    have := hi j
    omega
  · apply Nat.clog_le_of_le_pow
    rw [pow_succ,pow_add]
    have := lo j
    norm_num
    omega

def word : ℕ → List ℕ
  | 0 => []
  | j+1 => word j ++ [H (j+1) - H j]

theorem length (m : ℕ) : (word m).length = m := by
  induction m with
  | zero => rfl
  | succ j ih => simp [word,ih]

theorem digits (m : ℕ) : ∀ e ∈ word m, e=1 ∨ e=2 := by
  induction m with
  | zero => simp [word]
  | succ j ih =>
    intro e he
    rw [word,List.mem_append,List.mem_singleton] at he
    exact he.elim (ih e) (fun eq => by have := delta j; omega)

theorem sum_word (m : ℕ) : (word m).sum = H m := by
  induction m with
  | zero => simp [word,H,Nat.clog_one_right]
  | succ j ih =>
    rw [word,List.sum_append,ih,List.sum_singleton]
    have := delta j
    omega

theorem «prefix» {j m : ℕ} (h : j≤m) : (word m).take j = word j := by
  induction m,h using Nat.le_induction with
  | base => exact List.take_of_length_le (length j).le
  | succ k l ih =>
    rw [word,List.take_append_of_le_length (by rw [length];exact l),ih]

theorem displacement {y j : ℕ} (h : legal y (word j)) :
    0 ≤ (y:ℝ)-factor j (H j) * endpoint y (word j) ∧
    (y:ℝ)-factor j (H j) * endpoint y (word j) ≤ (j:ℝ)/3 := by
  have e := RootGap.gapSum h
  rw [length,sum_word] at e
  rw [e]
  constructor
  · unfold factor
    positivity
  · refine div_le_div_of_nonneg_right ?_ (by norm_num)
    calc
      _ ≤ ∑ _i ∈ range j, (1:ℝ) := by
        apply sum_le_sum
        intro i hi
        rw [BalanceChain.prefix (show i+1≤j from mem_range.mp hi),sum_word,factor,
          div_le_one (by positivity)]
        exact_mod_cast lo _
      _ = _ := by simp

theorem height {Y y m : ℕ} (a : 16*(m+1)*3^m ≤ Y) (l : Y-Y/(4*3^m) ≤ y)
    (r : y<Y) (h : legal y (word m)) {j : ℕ} (p : 0<j) (t : j≤m) :
    Y ≤ endpoint y ((word m).take j) ∧ endpoint y ((word m).take j) < 2*Y := by
  have q := RootGap.partialLegal h j
  rw [BalanceChain.prefix t] at q ⊢
  obtain ⟨u,v⟩ := displacement q
  rw [factor,div_mul_eq_mul_div] at u v
  have lower := (le_div_iff₀ (by positivity)).mp (sub_le_comm.mp v)
  have upper := (div_le_iff₀ (by positivity)).mp (sub_nonneg.mp u)
  let D := Y/(4*3^m)
  have hd : (D:ℝ)*(4*3^m) ≤ Y := by exact_mod_cast Nat.div_mul_le_self Y (4*3^m)
  have hl : (Y:ℝ) ≤ y+D := by exact_mod_cast Nat.sub_le_iff_le_add.mp l
  have ha : 16*((m:ℝ)+1)*3^m ≤ Y := by exact_mod_cast a
  have he : (3:ℝ)^j+1 ≤ 2^H j := by exact_mod_cast (bounds p).1
  have hf : (2:ℝ)^H j < 2*3^j := by exact_mod_cast (bounds p).2
  have hg : (2:ℝ)^H j ≤ 2*3^m := by
    exact hf.le.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by norm_num) t) (by norm_num))
  have hr : (y:ℝ) < Y := by exact_mod_cast r
  constructor
  · suffices (Y:ℝ) ≤ endpoint y (word j) by exact_mod_cast this
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (3:ℝ)^j)
    have b := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (Y:ℝ))
    have c := mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (2:ℝ)^H j)
    have d := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ (D:ℝ))
    have e := mul_le_mul (show (j:ℝ) ≤ m by exact_mod_cast t) hg (by positivity) (by positivity)
    linarith only [lower,b,c,d,e,ha,hd,show 0 < (3:ℝ)^m by positivity]
  · suffices (endpoint y (word j):ℝ) < 2*Y by exact_mod_cast this
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (3:ℝ)^j)
    have b := mul_lt_mul_of_pos_right hr (by positivity : 0 < (2:ℝ)^H j)
    have c := mul_le_mul_of_nonneg_left hf.le (by positivity : 0 ≤ (Y:ℝ))
    linarith only [upper,b,c]

#print axioms bounds
#print axioms digits
#print axioms height
end BalanceChain
