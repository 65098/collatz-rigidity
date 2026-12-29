-- Lean 4.30.0-rc2. Adaptive nested prefixes. Count each surviving odd step once.
import IslandPortPredict
namespace IslandPortMoving
open IslandPortSuffix IslandPortPredict IslandPortAverage IslandRestart Clock24
noncomputable section
def newOdd (x i t u : ℕ) : ℝ := (odds x u:ℝ)-odds x (min u (max i t))

theorem inc {x i t u : ℕ} (l : t≤u) :
    billOdd x i u-billOdd x i t=newOdd x i t u := by
  unfold billOdd newOdd
  rcases le_total i t with a|a
  · rw [min_eq_left (a.trans l),min_eq_left a,max_eq_right a,min_eq_right l];ring
  rw [min_eq_right a,max_eq_left a,min_comm u];ring

theorem moving {x M : ℕ} {T R : ℕ → ℕ} (p : Path x M T)
    (q : ∀ d<M, R d≤R (d+1)) :
    3*(∑ d ∈ Finset.range M, tail x d (R d) (T d))+6*tail x M (R M) (T M) ≤
      2*∑ d ∈ Finset.range M, newOdd x (R (d+1)) (T d) (T (d+1)) := by
  induction M with
  | zero =>
    have e : T 0=0 := by
      by_contra! g
      exact (p 0 le_rfl).2 0 (by omega) (by simp [Hit,odds])
    simp [e,tail]
  | succ M ih =>
    have a := ih (fun d l => p d (by omega)) (fun d l => q d (by omega))
    have b := IslandPortSuffix.recur (R (M+1)) p (Nat.lt_succ_self M)
    have g := p M (by omega)
    have v := p (M+1) le_rfl
    rw [inc (StripClock.first_le g v (by omega))] at b
    have c : tail x M (R (M+1)) (T M) ≤ tail x M (R M) (T M) := by
      unfold tail
      have r := q M (by omega)
      have h := part (x:=x) (d:=M) (t:=min (R (M+1)) (T M))
        (u:=min (R M) (T M)) (fun j l => g.2 j (by omega)) (by omega)
      linarith [h.1]
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    linarith

theorem joint {x M : ℕ} {T U R : ℕ → ℕ} (p : Path x M T) (q : Path (x+1) M U)
    (r : ∀ d<M, R d≤R (d+1)) :
    3*(∑ d ∈ Finset.range M, |innovation x d (R d) (T d) (U d)|) ≤
      2*∑ d ∈ Finset.range M, (newOdd x (R (d+1)) (T d) (T (d+1))+
        newOdd (x+1) (R (d+1)) (U d) (U (d+1))) := by
  have h : (∑ d ∈ Finset.range M, |innovation x d (R d) (T d) (U d)|) ≤
      ∑ d ∈ Finset.range M, (tail x d (R d) (T d)+tail (x+1) d (R d) (U d)) := by
    apply Finset.sum_le_sum
    intro d l
    have f := (Finset.mem_range.mp l).le
    unfold innovation
    rw [abs_le];constructor <;> linarith [nonneg (R d) (p d f),nonneg (R d) (q d f)]
  rw [Finset.sum_add_distrib] at h ⊢
  linarith [moving p r,moving q r,nonneg (R M) (p M le_rfl),nonneg (R M) (q M le_rfl)]
#print axioms joint
end
end IslandPortMoving
