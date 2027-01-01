import SieveLimit
open RankAudit RankAudit.Clock Filter Topology
namespace Q2Audit
noncomputable section

def roof (Y d : ℕ) := 4^d*Y/3^d
def highWindow (Y b : ℕ → ℕ) (d : ℕ) := shell (Y d) (roof (Y d) d) (b d) d

theorem roof_bounds (Y d : ℕ) :
    Y ≤ roof Y d ∧ roof Y d ≤ Y*2^d ∧ 2^(2*d)*Y ≤ 3^d*(roof Y d + 1) := by
  unfold roof
  refine ⟨(Nat.le_div_iff_mul_le (by positivity)).mpr ?_,Nat.div_le_of_le_mul ?_,?_⟩
  · rw [mul_comm Y]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
  · have l : 4^d ≤ 3^d*2^d := by rw [← mul_pow];exact Nat.pow_le_pow_left (by decide) _
    apply (Nat.mul_le_mul_right Y l).trans
    exact le_of_eq (by ring)
  · rw [pow_mul,show (2:ℕ)^2=4 by rfl]
    exact (Nat.lt_mul_div_succ _ (by positivity)).le

structure Tall (Y b : ℕ → ℕ) : Prop where
  band : ∀ᶠ d in atTop, b d ≤ d
  pos : ∀ᶠ d in atTop, 1 < Y d
  rate : Tendsto (fun d : ℕ => (d:ℝ) / Real.log (Y d)) atTop (𝓝 0)

namespace Tall
variable {Y b : ℕ → ℕ}
theorem dominates (h : Tall Y b) : ∀ᶠ d in atTop, 2^(20*d) ≤ Y d := by
  have c : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [h.pos,h.rate.eventually (gt_mem_nhds
    (by positivity : 0 < 1/(20*Real.log 2)))] with d yp hg
  have hp : (1:ℝ) < Y d := by exact_mod_cast yp
  have z := (div_lt_div_iff₀ (Real.log_pos hp) (by positivity : (0:ℝ) < 20*Real.log 2)).mp hg
  have e : Real.log ((2:ℝ)^(20*d)) < Real.log (Y d) := by
    rw [Real.log_pow]
    push_cast
    linarith
  have q := (Real.log_lt_log_iff (by positivity) (by positivity)).mp e
  exact_mod_cast q.le

theorem shift (h : Tall Y b) :
    ∀ᶠ n in atTop, Regime (Y (n+1)) (roof (Y (n+1)) (n+1)) (b (n+1)) n := by
  filter_upwards [(tendsto_add_atTop_nat 1).eventually h.dominates,
    (tendsto_add_atTop_nat 1).eventually h.band,(tendsto_add_atTop_nat 1).eventually h.pos,
    eventually_ge_atTop 4] with n hh hb hy hn
  obtain ⟨p,q,r⟩ := roof_bounds (Y (n+1)) (n+1)
  exact ⟨hb,hh,hn,r,q,(Nat.zero_lt_of_lt hy).trans_le p⟩

theorem good (h : Tall Y b) : ∀ᶠ d in atTop, (highWindow Y b d).Good (cutoff d) := by
  filter_upwards [h.dominates,h.band,h.pos,eventually_ge_atTop 5] with d hh hb hp hd
  cases d with
  | zero => omega
  | succ n =>
    obtain ⟨p,q,r⟩ := roof_bounds (Y (n+1)) (n+1)
    exact Regime.good ⟨hb,hh,by omega,r,q,(Nat.zero_lt_of_lt hp).trans_le p⟩

theorem shiftedRate (h : Tall Y b) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)/Real.log (Y (n+1))) atTop (𝓝 0) := by
  simpa [Function.comp_def] using h.rate.comp (tendsto_add_atTop_nat 1)

theorem zeros (h : Tall Y b) :
    Tendsto (fun d => (highWindow Y b d).zeroCost) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine tendsto_const_nhds.squeeze' Regime.tendDecay ?_ (h.shift.mono fun _ a => a.zeros)
  exact Eventually.of_forall fun _ => div_nonneg (by positivity) (Window.mass_nonneg _)

theorem smooth (h : Tall Y b) :
    Tendsto (fun d => (highWindow Y b d).smoothCost (cutoff d)) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have u := (h.shiftedRate.const_mul (56*Real.log 2)).add (Regime.tendDecay.const_mul 5)
  simp only [mul_zero,zero_add] at u
  refine tendsto_const_nhds.squeeze' u ?_ (h.shift.mono fun _ a => a.bill)
  exact Eventually.of_forall fun _ => Window.cost_nonneg fun _ _ => Nat.cast_nonneg _

theorem rankCore (h : Tall Y b) :
    Tendsto (fun d => let w := highWindow Y b d
                      w.err (fun y => w.r y - w.c y)) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  exact Regime.rankCore (Ys:=fun n => Y (n+1)) (Xs:=fun n => roof (Y (n+1)) (n+1))
    (bs:=fun n => b (n+1)) h.shift h.shiftedRate

theorem wide (h : Tall Y b)
    (br : Tendsto (fun d => (highWindow Y b d).breakCost) atTop (𝓝 0))
    (ho : Tendsto (fun d => (highWindow Y b d).holeCost) atTop (𝓝 0)) :
    Tendsto (fun d => (highWindow Y b d).err (fun y => (highWindow Y b d).r y - 2/3))
      atTop (𝓝 0) :=
  RankAudit.wide_limit _ _ h.good h.smooth h.zeros br ho
end Tall
end
end Q2Audit
#print axioms Q2Audit.Tall.good
#print axioms Q2Audit.Tall.smooth
#print axioms Q2Audit.Tall.zeros
#print axioms Q2Audit.Tall.rankCore
#print axioms Q2Audit.Tall.wide
