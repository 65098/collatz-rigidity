import Q3ShellCount

/-! Weighted parity moments on a common dyadic shell. -/
namespace RecordLong
open Finset Clock24 CrossScale Q3ParityShell Q3ShellCount

def wt (a b x r : ℕ) := a^odds x r * b^(r-odds x r)

theorem pair (a b x r : ℕ) :
    wt a b x (r+1) + wt a b (x+2^r) (r+1) = (a+b) * wt a b x r := by
  have e := DeepFork.shadow x 1 r
  simp only [mul_one] at e
  have o : 3^odds x r%2=1 := by rw [Nat.pow_mod];simp
  have u : (run x r%2=0 ∧ (run x r+3^odds x r)%2=1) ∨
      (run x r%2=1 ∧ (run x r+3^odds x r)%2=0) := by omega
  have l := Q3ParityShell.length x r
  have t : r+1-odds x r=r-odds x r+1 := by omega
  unfold wt
  rw [odds,odds.eq_2 (x+2^r) r,e.1,e.2]
  rcases u with ⟨c,d⟩|⟨c,d⟩ <;>
    rw [c,d,add_zero,Nat.add_sub_add_right,t,pow_succ,pow_succ] <;> ring

theorem complete (a b m r : ℕ) :
    (∑ i ∈ range (2^r), wt a b (m+i) r) = (a+b)^r := by
  induction r with
  | zero => simp [wt,odds]
  | succ r ih =>
    rw [pow_succ 2,mul_two,sum_range_add,←sum_add_distrib,pow_succ' (a+b),←ih,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [add_comm (2^r),←add_assoc]
    exact pair _ _ _ _

theorem extend {L r : ℕ} (h : r ≤ L) (a b m : ℕ) :
    (∑ i ∈ range (2^L), wt a b (m+i) r) = 2^(L-r) * (a+b)^r := by
  induction L, h using Nat.le_induction generalizing m with
  | base => simp [complete]
  | succ L u ih =>
    rw [pow_succ 2,mul_two,sum_range_add,ih]
    simp_rw [←add_assoc m (2^L)]
    rw [ih,show L+1-r = L-r+1 by omega,pow_succ,mul_two,add_mul]

theorem moment {L r : ℕ} (h : r ≤ L) (a b : ℕ) :
    (∑ x ∈ box L, wt a b x r) = 2^(L-r) * (a+b)^r := by
  rw [box,sum_Ico_eq_sum_range,pow_succ 2,mul_two,Nat.add_sub_cancel_left]
  exact extend h _ _ _

theorem short {L r : ℕ} (h : r ≤ L) :
    (∑ x ∈ box L, 3 ^ odds x r) = (2:ℕ)^L * 2^r := by
  have t := moment h 3 1
  rw [show 3+1=(2:ℕ)*2 by decide,mul_pow,←mul_assoc,←pow_add,Nat.sub_add_cancel h] at t
  simpa [wt] using t

theorem markov {L r : ℕ} (h : r ≤ L) (M : ℕ) :
    ((box L).filter fun x => M ≤ 3 ^ odds x r).card * M ≤ 2^L * 2^r := by
  rw [← short h,← smul_eq_mul,← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun x => M ≤ 3^odds x r) (box L)) (fun _ _ _ => Nat.zero_le _))
  exact sum_le_sum fun _ hx => (mem_filter.mp hx).2

theorem price {x r p a b : ℕ} (hb : 0 < b) (ha : b ≤ a) (u : p ≤ odds x r) :
    (b:ℝ)^r*((a:ℝ)/b)^p ≤ wt a b x r := by
  have v : (0:ℝ) < b := by exact_mod_cast hb
  have h : (1:ℝ) ≤ (a:ℝ)/b := (one_le_div v).mpr (by exact_mod_cast ha)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h u)
    (by positivity : (0:ℝ) ≤ (b:ℝ)^r)).trans_eq ?_
  unfold wt
  push_cast
  rw [div_pow, ←mul_div_assoc, div_eq_iff (by positivity),mul_assoc _ ((b:ℝ)^_),
    ← pow_add,Nat.sub_add_cancel (Q3ParityShell.length x r),mul_comm]

theorem bound {L r a b : ℕ} (h : r ≤ L) (hb : 0 < b) (ha : b ≤ a) (p : ℕ) :
    (((box L).filter fun x => p ≤ odds x r).card : ℝ) * ((b:ℝ)^r*((a:ℝ)/b)^p) ≤
      2^(L-r) * ((a:ℝ)+b)^r := by
  have u : (∑ x ∈ box L, (wt a b x r : ℝ)) = 2^(L-r) * ((a:ℝ)+b)^r := by
    exact_mod_cast moment h a b
  rw [← u,← nsmul_eq_mul, ← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun x => p ≤ odds x r) (box L)) (fun _ _ _ => by positivity))
  exact sum_le_sum fun _ hx => price hb ha (mem_filter.mp hx).2

theorem count (L p : ℕ) :
    (((box L).filter fun x => p ≤ odds x L).card : ℝ) * (2^L*(3/2)^p) ≤ 5^L := by
  convert bound (le_refl L) (by decide : 0<2) (by decide : 2≤3) p using 1
  norm_num

theorem eleven {L r : ℕ} (h : r ≤ L) (p : ℕ) :
    (((box L).filter fun x => p ≤ odds x r).card : ℝ) * (10^r*(11/10)^p) ≤ 2^(L-r)*21^r := by
  convert bound h (by decide : 0<10) (by decide : 10≤11) p using 1
  norm_num

#print axioms price
#print axioms count
#print axioms eleven
#print axioms moment
#print axioms short
#print axioms markov
end RecordLong
