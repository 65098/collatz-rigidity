-- Lean 4.30.0-rc2. Charge only odd steps beyond the common prefix.
import IslandPortLedger
namespace IslandPortSuffix
open IslandPortAverage IslandRestart CrossScale Clock24 OddCharge
noncomputable section
def tail (x D i t : ℕ) := err x D t - err x D (min i t)
def billOdd (x i t : ℕ) : ℝ := (odds x t:ℝ)-odds x (min i t)

theorem tick {x d t : ℕ} (p : ¬Hit d x t) :
    0≤err x d (t+1)-err x d t ∧
    3*(err x d (t+1)-err x d t)≤(odds x (t+1):ℝ)-odds x t := by
  unfold Hit at p
  have q : (2:ℝ)^t<3^odds x t*2^d := by exact_mod_cast lt_of_not_ge p
  unfold err
  rcases update x t with ⟨e,w,b⟩|⟨e,w,b⟩
  · rw [w,b,odds,e,Nat.add_zero];simp
  rw [w,b,odds,e,pow_succ' (3:ℝ),mul_assoc 3]
  push_cast
  have v : ((3:ℝ)*top x t+2^t-3*base x t)/(3*(3^odds x t*2^d))-
      ((top x t:ℝ)-base x t)/(3^odds x t*2^d) = 2^t/(3*(3^odds x t*2^d)) := by
    field_simp;ring
  rw [v]
  constructor
  · positivity
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

theorem part {x d t u : ℕ} (p : ∀ j<t, ¬Hit d x j) (l : u≤t) :
    0≤err x d t-err x d u ∧ 3*(err x d t-err x d u)≤(odds x t:ℝ)-odds x u := by
  induction t,l using Nat.le_induction with
  | base => simp
  | succ t _ ih =>
    obtain ⟨a,b⟩ := ih (fun i v => p i (by omega))
    obtain ⟨c,e⟩ := tick (p t (by omega))
    constructor <;> linarith

theorem nonneg {x D t : ℕ} (i : ℕ) (p : First D x t) : 0≤tail x D i t :=
  (part p.2 (min_le_right i t)).1

theorem recur {x M d : ℕ} {T : ℕ → ℕ} (i : ℕ) (p : Path x M T) (l : d<M) :
    3*tail x (d+1) i (T (d+1)) ≤ 3*tail x d i (T d)/2 +
      (billOdd x i (T (d+1))-billOdd x i (T d)) := by
  have q := p (d+1) l
  have b := StripClock.first_le (p d l.le) q (by omega)
  have v (t : ℕ) : err x (d+1) t=err x d t/2 := by
    unfold err;rw [pow_succ (2:ℝ) d,← mul_assoc];field_simp
  unfold tail billOdd
  rcases le_total i (T d) with g|g
  · rw [min_eq_left g,min_eq_left (g.trans b),v i]
    have u := (part q.2 b).2
    rw [v (T d)] at u
    linarith
  rw [min_eq_right g]
  linarith [(part q.2 (min_le_right i (T (d+1)))).2]

theorem sum {x M : ℕ} {T : ℕ → ℕ} (i : ℕ) (p : Path x M T) :
    3*(∑ d ∈ Finset.range M, tail x d i (T d))+6*tail x M i (T M)≤2*billOdd x i (T M) := by
  induction M with
  | zero =>
    have e : T 0=0 := by
      by_contra! g
      exact (p 0 le_rfl).2 0 (by omega) (by simp [Hit,odds])
    simp [e,tail,billOdd]
  | succ M ih =>
    have v := ih (fun d l => p d (by omega))
    have w := recur i p (Nat.lt_succ_self M)
    rw [Finset.sum_range_succ];linarith
#print axioms sum
end
end IslandPortSuffix
