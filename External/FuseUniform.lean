import FuseGoal
namespace FuseUniform
open Finset Classical GateTest FuseFamily FuseSchedule Filter Topology
noncomputable section

def failures (F : Tags) (t x N : ℕ) :=
  (range N).filter fun j => ¬together F t (x+j)

theorem finite (F : Tags) (t x N : ℕ) :
    ((failures F t x N).card:ℝ) ≤ ((N:ℝ)+2^t)*rate F t := by
  have block (m : ℕ) :
      ∑ i ∈ range (m*2^t), gap F t (x+i) ≤ (m:ℝ)*2^t*rate F t := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul,sum_range_add,Nat.cast_succ,add_mul,add_mul,one_mul]
      simp only [←Nat.add_assoc]
      exact add_le_add ih (segment F t _)
  let m := N/2^t+1
  have r : N ≤ m*2^t := by
    unfold m
    rw [Nat.succ_mul]
    have a := Nat.mod_add_div N (2^t)
    have b := Nat.mod_lt N (Nat.two_pow_pos t)
    rw [mul_comm (2^t)] at a
    omega
  have l : m*2^t ≤ N+2^t := by
    unfold m
    rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
  have e : ((failures F t x N).card:ℝ) = ∑ i ∈ range N, gap F t (x+i) := by
    unfold failures
    rw [←mul_one (((range N).filter _).card:ℝ),←nsmul_eq_mul,←sum_const,sum_filter]
    simp [gap]
  rw [e]
  apply le_trans _ ((block m).trans (mul_le_mul_of_nonneg_right
    (show (m:ℝ)*2^t ≤ N+2^t by exact_mod_cast l) (nonneg _ _)))
  apply sum_le_sum_of_subset_of_nonneg (range_mono r)
  intro _ _ _
  unfold gap;split <;> norm_num

theorem uniform {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ t in atTop, ∀ x N : ℕ, 2^t ≤ N →
      ((failures (tags t) t x N).card:ℝ) ≤ ε*N := by
  filter_upwards [vanishes.eventually (gt_mem_nhds (half_pos e))] with t a
  intro x N u
  have p : (2:ℝ)^t ≤ N := by exact_mod_cast u
  apply (finite ..).trans
  linarith only [mul_le_mul_of_nonneg_left a.le (Nat.cast_nonneg (α:=ℝ) N),
    mul_le_mul_of_nonneg_right p (nonneg (tags t) t)]

def changes (x N : ℕ) :=
  (range N).filter fun j => ¬(Converges (x+j) ↔ Converges (x+j+1))

theorem boundary {ε : ℝ} (e : 0 < ε) :
    ∃ L, ∀ x N : ℕ, L ≤ N → ((changes x N).card:ℝ) ≤ ε*N := by
  obtain ⟨t,h,a⟩ := ((uniform e).and (covers 0 1)).exists
  refine ⟨2^t,?_⟩
  intro x N l
  apply le_trans _ (h x N l)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro j b
  obtain ⟨u,v⟩ := mem_filter.mp b
  refine mem_filter.mpr ⟨u,fun g => v ?_⟩
  simpa [FuseFamily.map] using labels g (0,1) a
open Lean in
run_cmd do
  let env ← getEnv
  for (n,deps) in #[
    (`FuseState.mem, #[]),
    (`FuseState.le, #[]),
    (`FuseState.good, #[]),
    (`FuseState.below, #[]),
    (`FuseState.cap, #[]),
    (`FuseState.parity, #[]),
    (`FuseState.fall, #[`FuseState.cap,`FuseState.good,`FuseState.below]),
    (`FuseRoot.ap, #[]),
    (`FuseRoot.pp, #[]),
    (`FuseRoot.rootPos, #[]),
    (`FuseRoot.sq, #[]),
    (`FuseRoot.light, #[]),
    (`FuseRoot.heavy, #[]),
    (`FuseRoot.evenLo, #[]),
    (`FuseRoot.evenHi, #[]),
    (`FuseRoot.evenZero, #[]),
    (`FuseRoot.up, #[]),
    (`FuseRoot.flip, #[]),
    (`FuseRoot.down, #[]),
    (`FuseRoot.error, #[]),
    (`FuseDrift.lower, #[]),
    (`FuseDrift.bound, #[]),
    (`FuseDrift.concave, #[]),
    (`FuseDrift.surcharge, #[]),
    (`FuseDrift.even, #[`FuseState.fall,`FuseRoot.evenZero,`FuseRoot.evenHi,`FuseRoot.evenLo,`FuseRoot.error]),
    (`FuseDrift.oddCost, #[`FuseRoot.up,`FuseRoot.down,`FuseRoot.error,`FuseDrift.surcharge]),
    (`FuseDrift.odd, #[`FuseDrift.concave,`FuseDrift.oddCost]),
    (`FuseDrift.outside, #[`FuseDrift.odd,`FuseDrift.even,`FuseRoot.flip]),
    (`FuseReach.zero, #[]),
    (`FuseReach.all, #[`FuseReach.zero]),
    (`FuseMaximum.pos, #[]),
    (`FuseMaximum.box, #[`FuseDrift.bound]),
    (`FuseMaximum.smallBox, #[]),
    (`FuseMaximum.barrier, #[`FuseMaximum.box,`FuseReach.all,`FuseDrift.outside]),
    (`FuseMaximum.vanish, #[`FuseMaximum.barrier,`FuseMaximum.smallBox,`FuseReach.all]),
    (`FuseLimit.zero, #[]),
    (`FuseLimit.pos, #[]),
    (`FuseLimit.cap, #[]),
    (`FuseLimit.decreasing, #[]),
    (`FuseLimit.limit, #[`FuseMaximum.vanish,`FuseLimit.zero,`FuseLimit.pos,`FuseLimit.cap,`FuseLimit.decreasing]),
    (`FuseStep.parity, #[]),
    (`FuseStep.evenT, #[]),
    (`FuseStep.oddT, #[]),
    (`FuseStep.update, #[`FuseStep.parity,`FuseStep.oddT,`FuseStep.evenT]),
    (`FuseCount.bit, #[]),
    (`FuseCount.pair, #[]),
    (`FuseCount.child, #[`FuseCount.bit]),
    (`FuseCount.steps, #[]),
    (`FuseCount.count, #[`FuseCount.pair,`FuseCount.child,`FuseStep.update,`FuseCount.steps]),
    (`FuseCount.adjacent, #[`FuseCount.count]),
    (`FuseCount.affine, #[`FuseCount.count]),
    (`FuseFamily.decay, #[`FuseLimit.limit]),
    (`FuseFamily.nonneg, #[]),
    (`FuseFamily.one, #[]),
    (`FuseFamily.segment, #[`FuseCount.affine,`FuseFamily.one]),
    (`FuseFamily.long, #[]),
    (`FuseFamily.longShell, #[`FuseFamily.long]),
    (`FuseFamily.labels, #[`WordCover.reach]),
    (`FuseSchedule.valid, #[]),
    (`FuseSchedule.grow, #[`FuseFamily.decay]),
    (`FuseSchedule.vanishes, #[`FuseSchedule.grow,`FuseSchedule.valid]),
    (`FuseSchedule.covers, #[]),
    (`FuseMass.dropped, #[`FuseFamily.longShell]),
    (`FuseMass.upper, #[`FuseMass.dropped,`ResidueBand.width,`ResidueHarmonic.separated]),
    (`FuseStatic.swapHeight, #[`ResidueImage.exactValue]),
    (`FuseStatic.equal, #[`FuseStatic.swapHeight]),
    (`FuseStatic.fixed, #[`FuseStatic.equal,`ResidueImage.interval]),
    (`FuseStatic.finish, #[`FuseStatic.fixed,`FluxHeight.finiteHeight]),
    (`FuseSieve.decay, #[`FuseSchedule.vanishes]),
    (`FuseSieve.bound, #[`FuseStatic.finish,`FuseMass.upper,`FuseFamily.labels]),
    (`FuseSieve.rectangle, #[]),
    (`FuseSieve.stabilize, #[`FluxHeight.finiteHeight]),
    (`FuseGoal.small, #[`FuseSieve.decay]),
    (`FuseGoal.sufficient, #[`FuseGoal.small,`FuseSieve.bound]),
    (`FuseGoal.empty, #[]),
    (`FuseGoal.criterion, #[`FuseGoal.empty,`FuseSieve.stabilize,`FuseGoal.sufficient,`ResidueHarmonic.criterion]),
    (`FuseGoal.necessary, #[`FuseGoal.criterion]),
    (`FuseUniform.finite, #[`FuseFamily.segment]),
    (`FuseUniform.uniform, #[`FuseUniform.finite,`FuseSchedule.vanishes]),
    (`FuseUniform.boundary, #[`FuseUniform.uniform,`FuseFamily.labels,`FuseSchedule.covers])] do
    let some ci := env.find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep} for {n}"
    logInfo m!"Checked {n} {axs}"
end
end FuseUniform
