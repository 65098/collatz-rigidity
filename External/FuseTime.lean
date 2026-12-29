import FuseCharge
namespace FuseTime
open Finset Classical Filter Topology FuseState FuseDrift FuseLimit FuseCharge
noncomputable section

def total (t : ℕ) (w : State) := ∑ i ∈ range t, miss i w
def Ready (T : ℕ) := ∀ w, small w → miss T w ≤ 1/2

theorem ready : ∃ T : ℕ, Ready T := by
  obtain ⟨S,z,a⟩ := FuseMaximum.smallBox
  have g : ∀ᶠ T : ℕ in atTop, ∀ w ∈ S, miss T w ≤ 1/2 := by
    rw [eventually_all_finset]
    intro w _
    exact (limit w).eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2))
  obtain ⟨T,b⟩ := g.exists
  exact ⟨T,fun w u => b w ((a _ z).2 w u)⟩

theorem bounds (t : ℕ) (w : State) : 0 ≤ total t w ∧ total t w ≤ t := by
  refine ⟨sum_nonneg (fun i _ => FuseLimit.pos i w),?_⟩
  exact (sum_le_sum (s:=range t) (fun i _ => FuseLimit.cap i w)).trans (by simp)

theorem recurrence (t : ℕ) (w : State) :
    2*total (t+1) w = 2*miss 0 w + total t (lo w)+total t (hi w) := by
  unfold total
  rw [sum_range_succ',mul_add,mul_sum]
  simp_rw [miss.eq_2]
  simp only [mul_div_cancel₀ _ (two_ne_zero : (2:ℝ)≠0),sum_add_distrib]
  ring

theorem diff (t : ℕ) (w : State) (a : w≠(0,0)) :
    2*total t w = total t (lo w)+total t (hi w)+2*(1-miss t w) := by
  have v := recurrence t w
  have g : total (t+1) w = total t w+miss t w := sum_range_succ _ _
  rw [g,miss,if_neg a] at v
  linarith only [v]

def barrier (T H : ℕ) (w : State) := work H w + 5000000*H*total T w

theorem lower (T H : ℕ) (w : State) : (H:ℝ)*w.1 ≤ barrier T H w :=
  (FuseCharge.lower H w).trans (le_add_of_nonneg_right
    (mul_nonneg (by positivity) (bounds T w).1))

theorem drift {T H : ℕ} (a : Ready T) (p : 0 < H) (w : State) (e : w≠(0,0))
    (u : w.1 < H) :
    2+barrier T H (lo w)+barrier T H (hi w) ≤ 2*barrier T H w := by
  have d := FuseCharge.step H w p u
  unfold barrier
  have b := congrArg (fun x : ℝ => 5000000*H*x) (diff T w e)
  simp only at b
  split at d
  · rename_i h
    linarith only [d,b,mul_le_mul_of_nonneg_left (a w h) (Nat.cast_nonneg (α:=ℝ) H)]
  linarith only [d,b,mul_le_mul_of_nonneg_left (FuseLimit.cap T w) (Nat.cast_nonneg (α:=ℝ) H)]

theorem stopped {T H : ℕ} (a : Ready T) (p : 0 < H) (w : State) (t : ℕ)
    (l : t ≤ H*H) : total t w ≤ barrier T H w := by
  induction t generalizing w with
  | zero =>
    have h := lower T H w
    exact (bounds 0 w).2.trans (by push_cast;exact le_trans (by positivity) h)
  | succ t ih =>
    by_cases q : w=(0,0)
    · subst w
      simpa [total,FuseLimit.zero] using (show 0 ≤ barrier T H (0,0) from
        (show (0:ℝ) ≤ H*((0,0):State).1 by positivity).trans (lower ..))
    by_cases h : w.1 < H
    · have r := recurrence t w
      rw [miss,if_neg q] at r
      linarith only [r,ih (lo w) (by omega),ih (hi w) (by omega),drift a p w q h]
    exact (bounds _ _).2.trans (le_trans
      (by exact_mod_cast l.trans (Nat.mul_le_mul_left H (le_of_not_gt h))) (lower T H w))

theorem tail {T H : ℕ} (a : Ready T) (p : 0 < H) (w : State) :
    (H:ℝ)*miss (H*H) w ≤ 32*w.1+300000000+FuseRoot.a^w.1*FuseRoot.root w.2+5000000*T := by
  have d : (H:ℝ)*H*miss (H*H) w ≤ total (H*H) w := by
    have r := sum_le_sum (s:=range (H*H))
      (fun i I => decreasing w (mem_range.mp I).le)
    simpa [total,nsmul_eq_mul] using r
  have r := d.trans (stopped a p w _ le_rfl)
  unfold barrier at r
  apply le_of_mul_le_mul_left _ (show 0 < (H:ℝ) by positivity)
  linarith only [r,FuseCharge.upper H w p,mul_le_mul_of_nonneg_left (bounds T w).2
    (Nat.cast_nonneg (α:=ℝ) H)]
#print axioms tail
end
end FuseTime
