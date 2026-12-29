-- Lean 4.30.0-rc2. Reduced signed discrepancy on a simultaneous prefix.
import IslandPortRatioProduct
import IslandPortMean
namespace IslandPortRatioReduced
open CrossScale Clock24 GateTest IslandPortRatioProduct IslandPortAverage
open IslandPortPhase IslandPortMean IslandRestart OddCharge
noncomputable section
def diff (x t : ℕ) : ℤ :=
  3^(odds (x+1) t-odds x t)*run x t-3^(odds x t-odds (x+1) t)*run (x+1) t
def gap (x t : ℕ) := odds (x+1) t-odds x t+(odds x t-odds (x+1) t)
theorem factorize (x t : ℕ) :
    (3:ℤ)^min (odds x t) (odds (x+1) t)*diff x t =
    (U x (x+1) t:ℤ)-U (x+1) x t := by
  unfold diff U
  push_cast
  rw [mul_sub,← mul_assoc,← mul_assoc _ _ (run (x+1) t:ℤ),← pow_add,← pow_add,
      show min (odds x t) (odds (x+1) t)+(odds (x+1) t-odds x t)=odds (x+1) t by omega,
      show min (odds x t) (odds (x+1) t)+(odds x t-odds (x+1) t)=odds x t by omega]
theorem nonzero {x : ℕ} (d : ¬(Converges x ↔ Converges (x+1))) (t : ℕ) : diff x t≠0 := by
  intro e
  have f := factorize x t
  rw [e,mul_zero,eq_comm,sub_eq_zero] at f
  exact neq d t (by exact_mod_cast f)

theorem up {x d t u : ℕ} (l : t≤u) : err x d t≤err x d u := by
  induction u,l using Nat.le_induction with
  | base => exact le_rfl
  | succ u _ ih =>
    apply ih.trans
    unfold err
    rcases update x u with ⟨m,s,r⟩|⟨m,s,r⟩
    · rw [s,r,odds,m,add_zero]
    rw [s,r,odds,m,pow_succ' (3:ℝ),mul_assoc 3]
    push_cast
    rw [le_div_iff₀ (by positivity),mul_left_comm _ 3,div_mul_cancel₀ _ (by positivity)]
    linarith [show (0:ℝ)<2^u by positivity]

theorem scaled (x d t : ℕ) :
    (diff x t:ℝ) = (3:ℝ)^gap x t * min (scale d x t) (scale d (x+1) t) *
      (err x d t - err (x+1) d t - 1/2^d) := by
  unfold diff gap
  push_cast
  rw [basic x d t,basic (x+1) d t]
  push_cast
  rcases le_total (odds x t) (odds (x+1) t) with l|l
  · have a : scale d (x+1) t = 3^(odds (x+1) t-odds x t)*scale d x t := by
      unfold scale;rw [← mul_div_assoc,← mul_assoc,← pow_add,Nat.sub_add_cancel l]
    rw [a,min_eq_left (le_mul_of_one_le_left (by unfold scale;positivity) (one_le_pow₀ (by norm_num))),
      Nat.sub_eq_zero_of_le l,add_zero,pow_zero]
    ring
  have a : scale d x t = 3^(odds x t-odds (x+1) t)*scale d (x+1) t := by
    unfold scale;rw [← mul_div_assoc,← mul_assoc,← pow_add,Nat.sub_add_cancel l]
  rw [a,min_eq_right (le_mul_of_one_le_left (by unfold scale;positivity) (one_le_pow₀ (by norm_num))),
    Nat.sub_eq_zero_of_le l,zero_add,pow_zero]
  ring

def price (x t : ℕ) := |(diff x t:ℝ)| / 3^gap x t
theorem bound {x d i j : ℕ} (f : First d x i) (g : First d (x+1) j) :
    price x (min i j) ≤ err x d i + err (x+1) d j + 1 := by
  let t := min i j
  have l : min (scale d x t) (scale d (x+1) t) ≤ 1 := by
    rcases le_total i j with h|h
    · unfold t;rw [min_eq_left h];exact (min_le_left ..).trans (size f).2
    unfold t;rw [min_eq_right h];exact (min_le_right ..).trans (size g).2
  unfold price
  rw [scaled x d, mul_assoc,abs_mul,abs_of_pos (by positivity : (0:ℝ)<3^gap x (min i j)),
      mul_div_cancel_left₀ _ (by positivity),abs_mul,abs_of_nonneg (by unfold scale;positivity :
      0 ≤ min (scale d x (min i j)) (scale d (x+1) (min i j)))]
  apply (mul_le_of_le_one_left (abs_nonneg _) l).trans
  have a := up (x:=x) (d:=d) (min_le_left i j)
  have b := up (x:=x+1) (d:=d) (min_le_right i j)
  have c : (1:ℝ)/2^d≤1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
    (one_le_pow₀ (by norm_num)) |>.trans (by norm_num)
  rw [abs_le]
  constructor <;> linarith [pos x d (min i j),pos (x+1) d (min i j), show (0:ℝ)<1/2^d by positivity]

theorem lower {x t r : ℕ} (d : ¬(Converges x ↔ Converges (x+1)))
    (p : (2:ℤ)^r ∣ diff x t) : (2:ℝ)^r/3^gap x t ≤ price x t := by
  obtain ⟨k,h⟩ := p
  have a : 1≤ |k| := by
    have e := nonzero d t
    rw [h] at e
    have : k≠0 := fun v => e (by rw [v,mul_zero])
    have := abs_pos.mpr this;omega
  unfold price
  rw [h]
  push_cast
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^r)]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity)
    (by exact_mod_cast a)) (by positivity)

theorem good {x d i j r : ℕ} (a : ¬(Converges x ↔ Converges (x+1)))
    (f : First d x i) (g : First d (x+1) j) (v : Good x d i j)
    (p : (2:ℤ)^r ∣ diff x (min i j)) :
    2^r ≤ 385*3^gap x (min i j) := by
  have e := (lower a p).trans (bound f g)
  have c : (2:ℝ)^r/3^gap x (min i j) ≤ 385 := by unfold Good at v;linarith
  rw [div_le_iff₀ (by positivity)] at c
  exact_mod_cast c

theorem total {x M : ℕ} {L R : ℕ → ℕ} (p : Path x M L) (q : Path (x+1) M R) :
    (∑ d ∈ Finset.range M, price x (min (L d) (R d))) ≤
      2*(L M:ℝ)+2*(R M:ℝ)+M := by
  apply (Finset.sum_le_sum (s:=Finset.range M) (fun d e =>
    bound (p d (Finset.mem_range.mp e).le) (q d (Finset.mem_range.mp e).le))).trans
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  linarith [IslandPortAverage.sum p,IslandPortAverage.sum q,pos x M (L M),pos (x+1) M (R M)]
#print axioms good
#print axioms total
end
end IslandPortRatioReduced
