import MinStats
namespace MinThreshold
open Filter Topology TimedClock MinDrift MinRadius Clock24
noncomputable section
variable {n x j : ℕ}

theorem margin : 1+1/10000000 ≤ (3.47606:ℝ)*D := by
  have f := Real.sum_range_le_log_div (by norm_num : (0:ℝ) ≤ 1/7) (by norm_num) 4
  rw [show (1+1/7)/(1-1/7:ℝ) = 4/3 by norm_num,←dlog] at f
  norm_num [Finset.sum_range_succ] at f
  linarith only [f]

theorem smallRad (c : ℕ) : ∀ᶠ n in atTop, (c:ℝ)*rad n ≤ n := by
  filter_upwards [TimedFloor.room (c*c)] with n h
  have j : (c:ℝ)*c*(n.log2+1:ℝ) ≤ n := by exact_mod_cast h
  apply le_of_sq_le_sq _ (by positivity)
  unfold rad
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left j (Nat.cast_nonneg (α:=ℝ) n)]

theorem height (p : 0<x) (a : 4 ≤ bits x) : (bits x:ℝ) ≤ 4*Real.log x := by
  have f := Real.log_le_log (by positivity : (0:ℝ)<2^x.log2)
    (show (2:ℝ)^x.log2 ≤ x by exact_mod_cast Nat.log2_self_le p.ne')
  rw [Real.log_pow] at f
  have q : (bits x:ℝ) ≤ 2*(x.log2:ℝ) := by
    exact_mod_cast (show bits x ≤ 2*x.log2 by unfold bits at *;omega)
  linarith only [q,f,mul_le_mul_of_nonneg_left
    (show (1:ℝ)/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (α:=ℝ) x.log2)]

theorem tiny : ∀ᶠ x in atTop, 25000*radius x ≤ Real.log x/10000000 := by
  filter_upwards [RapidLimit.large.eventually (smallRad 1000000000000),
    RapidLimit.large.eventually (eventually_ge_atTop 4),eventually_gt_atTop 0] with x a b c
  unfold radius
  norm_num at a
  linarith only [a,height c b]

def onTime (x j : ℕ) :=
  (j:ℝ) ≤ 6.95212*Real.log x ∧ (odds x j:ℝ) ≤ 3.47606*Real.log x ∧
    ((j+odds x j:ℕ):ℝ) ≤ 10.42818*Real.log x

theorem window (p : 0<x) (v : 25000*radius x ≤ Real.log x/10000000)
    (g : close x j) : onTime x j := by
  have q : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast p : (1:ℝ)≤x)
  have e := mul_le_mul_of_nonneg_right margin q
  obtain ⟨a,b,c⟩ := g
  unfold onTime
  refine ⟨le_of_mul_le_mul_left ?_ driftPos,le_of_mul_le_mul_left ?_ driftPos,
    le_of_mul_le_mul_left ?_ driftPos⟩
  · linarith only [(abs_le.mp a).2,v,e]
  · linarith only [(abs_le.mp b).2,v,e]
  linarith only [(abs_le.mp c).2,v,e]
#print axioms window
end
end MinThreshold
