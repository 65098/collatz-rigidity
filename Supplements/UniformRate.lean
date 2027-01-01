import FinalGoal
import UniformBarrier
import RightStrip
import TurnSeries
namespace UniformBarrier
open ActiveWalk Filter Finset
noncomputable section

def scaleAt (n : ℕ) : ℝ := (n.sqrt:ℝ)+1

theorem rateBounds : ∃ D : ℝ, 1 ≤ D ∧ ∀ n, 1 ≤ D*scaleAt n*frac n ∧
     scaleAt n*frac n ≤ D := by
  obtain ⟨A,p,a⟩ := envelope
  obtain ⟨C,q,c⟩ := allBad
  refine ⟨A+2*C,by linarith,fun n => ?_⟩
  have r : 0≤scaleAt n := by unfold scaleAt;positivity
  constructor
  · have u := a n.sqrt n (by rw [pow_two];exact (Nat.lt_succ_sqrt n).le)
    exact u.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show A≤A+2*C by linarith) r) (positive n))
  unfold scaleAt
  by_cases z : n.sqrt=0
  · rw [z,Nat.cast_zero,zero_add,one_mul]
    have l := decreasing (Nat.zero_le n)
    rw [start] at l
    linarith
  have k : 1≤n.sqrt := by omega
  have t : n.sqrt^2≤n := by rw [pow_two];exact Nat.sqrt_le _
  have g : (n.sqrt:ℝ)*frac n≤C := (mul_le_mul_of_nonneg_left (decreasing t)
      (Nat.cast_nonneg _)).trans (c n.sqrt k)
  have b : (1:ℝ) ≤ n.sqrt := by exact_mod_cast k
  nlinarith [positive n]

theorem exactRate (d : ℕ → ℕ) (w : ℕ → ℝ) (v : ∀ n, 0≤w n) :
    Summable (fun i => w i*frac (d i)) ↔ Summable (fun i => w i/scaleAt (d i)) := by
  obtain ⟨D,p,c⟩ := rateBounds
  constructor
  · intro h
    apply Summable.of_nonneg_of_le _ _ (h.mul_left D)
    · intro i
      exact div_nonneg (v _) (by unfold scaleAt;positivity)
    intro i
    rw [div_le_iff₀ (by unfold scaleAt;positivity)]
    linarith [mul_le_mul_of_nonneg_left (c (d i)).1 (v i)]
  intro h
  apply Summable.of_nonneg_of_le (fun i => mul_nonneg (v i) (positive _)) _ (h.mul_left D)
  intro i
  rw [←mul_div_assoc,le_div_iff₀ (by unfold scaleAt;positivity)]
  linarith [mul_le_mul_of_nonneg_left (c (d i)).2 (v i)]

theorem frac_pos (n : ℕ) : 0<frac n := by
  obtain ⟨D,p,w⟩ := rateBounds
  have e := (w n).1
  exact lt_of_le_of_ne (positive n) fun f => by rw [←f,mul_zero] at e;norm_num at e

def share (h : ℕ) := LeakSeries.term h / frac h

theorem normalized :
    CollatzGoal.FinalBound ↔ Summable (fun h => share h/scaleAt h) := by
  rw [← CollatzGoal.criterion,TurnSeries.criterion]
  have e : (fun i => share i * frac i) = LeakSeries.term := by
    funext i
    exact div_mul_cancel₀ _ (frac_pos i).ne'
  have h := exactRate id share (fun i => div_nonneg
    (by unfold LeakSeries.term;positivity) (positive i))
  simp only [id_eq,e] at h
  exact h
#print axioms rateBounds
#print axioms exactRate
#print axioms frac_pos
#print axioms normalized
end
end UniformBarrier
