import RapidWeights
namespace RapidGoal
open Finset Classical Filter Topology GateTest GridVisit RapidWeights TimedClock
noncomputable section

theorem room {M : ℕ} (p : 0<M) (a : 128 ≤ bits M) : (bits M)^12 ≤ M := by
  have g (n : ℕ) (h : 128 ≤ n) : n^12*4 ≤ 2^n := by
    induction n,h using Nat.le_induction with
    | base => decide
    | succ n h ih =>
      have e : (n+1)^12 ≤ n^12*2 := by
        apply Nat.le_of_mul_le_mul_left _ (by decide : 0<64^12)
        have t := Nat.pow_le_pow_left (show 64*(n+1) ≤ 65*n by omega) 12
        rw [mul_pow,mul_pow] at t
        linarith only [t,Nat.mul_le_mul_right (n^12) (by decide : 65^12 ≤ 64^12*2)]
      rw [pow_succ 2]
      omega
  have y := (g _ a).trans (RapidSites.size p).2
  omega

theorem negligible (c : ℕ) : ∀ᶠ M in atTop, c*(RapidShort.slow M).card < M := by
  have g := RapidLimit.small.const_mul (c:ℝ)
  rw [mul_zero] at g
  filter_upwards [g.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),eventually_gt_atTop 0] with M h p
  change (c:ℝ)*((RapidShort.slow M).card/M) < 1 at h
  rw [←mul_div_assoc,div_lt_one (Nat.cast_pos.mpr p)] at h
  exact_mod_cast h

theorem necessary (h : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ c L : ℕ, 0<c ∧ ∀ M≥L, ∀ H, (bits M)^12 ≤ H → H ≤ M →
      ∀ J, M ≤ c*load M H J := by
  obtain ⟨d,K,p⟩ := BoundaryDensity.both h
  obtain ⟨A,w⟩ := eventually_atTop.1 (negligible (2*d))
  refine ⟨2*d+1,K+A,by omega,?_⟩
  intro M m H l u J
  have e := (p M (by omega)).2.trans (Nat.mul_le_mul_left d
    ((RapidCriterion.contains M J).trans (RapidWeights.bound l u J)))
  linarith only [e,w M (by omega),Nat.zero_le (load M H J)]

def sparse := ∀ c L : ℕ, 0<c → ∃ M ≥ L, ∃ J, c*load M ((bits M)^12) J < M

theorem sufficient (g : sparse) : ∀ x, 0<x → Converges x := by
  intro x p
  by_contra e
  obtain ⟨c,L,a,f⟩ := necessary ⟨x,p,e⟩
  obtain ⟨N,u⟩ := eventually_atTop.1 (RapidLimit.large.eventually (eventually_ge_atTop 128))
  obtain ⟨M,v,J,s⟩ := g c (N+L+1) a
  exact s.not_ge (f M (by omega) _ le_rfl (room (by omega) (u M (by omega))) J)

theorem finite (g : ∀ x, 0<x → Converges x) (M H : ℕ) :
    ∃ J, load M H J = 0 := by
  have a : ∀ z, ∃ i, 0<z → CrossScale.run z i = 1 := by
    intro z
    by_cases h : 0<z
    · obtain ⟨i,e⟩ := g z h
      exact ⟨i,fun _ => e⟩
    exact ⟨0,fun p => (h p).elim⟩
  choose f hf using a
  let J := (targets H).sup f
  refine ⟨J,?_⟩
  apply sum_eq_zero
  intro z hz
  obtain ⟨y,e⟩ := mem_filter.mp hz
  by_cases p : 0<z
  · have u : f z ≤ J := le_sup (f:=f) y
    exact (e ⟨f z,by omega,by rw [hf z p];decide⟩).elim
  · apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro x w
    obtain ⟨r,t,lt,b⟩ := mem_filter.mp w
    have l := mem_Ico.mp r
    have h : 0<CrossScale.run x t := by
      clear b lt
      induction t with
      | zero => rw [CrossScale.run];omega
      | succ t ih => rw [CrossScale.run];unfold CrossScale.T;split <;> omega
    rw [b.1] at h
    exact p h

theorem criterion : sparse ↔ ∀ x, 0<x → Converges x := by
  refine ⟨sufficient,?_⟩
  intro g c L _
  obtain ⟨J,w⟩ := finite g (L+1) ((bits (L+1))^12)
  exact ⟨L+1,by omega,J,by rw [w,mul_zero];omega⟩
open Lean in
run_cmd do
  let env ← getEnv
  for (n,deps) in #[
    (`RapidCut.logBound, #[]),
    (`RapidCut.rate, #[`RapidCut.logBound]),
    (`RapidCut.descent, #[`RapidCut.rate,`IslandPortRatioFutureDrop.affine]),
    (`RapidCut.payment, #[]),
    (`RapidCut.height, #[]),
    (`RapidPath.logarithm, #[]),
    (`RapidPath.ample, #[`RapidPath.logarithm]),
    (`RapidPath.cap, #[`RapidPath.ample]),
    (`RapidPath.big, #[]),
    (`RapidPath.enter, #[`DensityDescent.regular,`RapidCut.descent,`RapidCut.payment]),
    (`RapidPath.fast, #[`RapidPath.cap,`RapidPath.enter]),
    (`RapidPath.landing, #[`RapidPath.fast]),
    (`RapidClock.mono, #[]),
    (`RapidClock.decay, #[]),
    (`RapidClock.segment, #[`RapidClock.decay,`DensityDescent.regular,`RapidCut.descent,`RapidCut.payment]),
    (`RapidClock.clock, #[`RapidClock.segment]),
    (`RapidBudget.room, #[]),
    (`RapidBudget.wide, #[]),
    (`RapidBudget.early, #[`RapidPath.big]),
    (`RapidBudget.many, #[`RapidPath.enter,`RapidPath.landing,`RapidBudget.early,`LandingAverage.many]),
    (`RapidFiber.same, #[`GuardPackSpace.line]),
    (`RapidFiber.width, #[`RapidFiber.same,`LandingBudget.line]),
    (`RapidFiber.ratio, #[]),
    (`RapidFiber.near, #[]),
    (`RapidFiber.narrow, #[`RapidClock.clock,`RapidFiber.ratio,`RapidFiber.near]),
    (`RapidSites.size, #[]),
    (`RapidSites.room, #[]),
    (`RapidSites.track, #[`RapidPath.landing]),
    (`RapidSites.hit, #[`RapidSites.track]),
    (`RapidSites.localRow, #[`RapidFiber.narrow,`RapidFiber.width]),
    (`RapidSites.row, #[`RapidSites.localRow,`RapidSites.hit]),
    (`RapidSites.localCover, #[`RapidBudget.many]),
    (`RapidSites.cover, #[`RapidSites.localCover]),
    (`RapidEstimate.rowReal, #[`RapidSites.row]),
    (`RapidEstimate.keptReal, #[`RapidEstimate.rowReal,`RapidSites.cover]),
    (`RapidEstimate.exception, #[`PortResidualMask.cost]),
    (`RapidEstimate.bound, #[`RapidEstimate.exception,`RapidEstimate.keptReal]),
    (`RapidEstimate.count, #[]),
    (`RapidEstimate.original, #[`RapidEstimate.bound,`RapidEstimate.count]),
    (`RapidCriterion.contains, #[]),
    (`RapidCriterion.small, #[]),
    (`RapidCriterion.necessary, #[`BoundaryDensity.both,`RapidCriterion.contains,`RapidEstimate.bound]),
    (`RapidCriterion.sufficient, #[`RapidCriterion.necessary]),
    (`RapidLocal.width, #[]),
    (`RapidLocal.thin, #[`IslandPortRatioFutureTail.cost]),
    (`RapidLocal.costBound, #[`RapidLocal.thin,`RapidLocal.width]),
    (`RapidLocal.down, #[`RapidCut.descent,`PortResidualMask.test]),
    (`RapidScale.high, #[`RapidPath.logarithm]),
    (`RapidScale.growth, #[]),
    (`RapidScale.rangeBound, #[]),
    (`RapidScale.reserve, #[]),
    (`RapidScale.money, #[`RapidLocal.costBound,`RapidScale.growth,`RapidScale.rangeBound]),
    (`RapidScale.radBound, #[]),
    (`RapidScale.clocks, #[`RapidScale.radBound]),
    (`RapidShort.row, #[`RapidScale.high,`RapidScale.reserve,`RapidLocal.down,`RapidSites.track,`RapidSites.localRow]),
    (`RapidShort.per, #[`RapidScale.clocks,`RapidScale.money,`RapidShort.row]),
    (`RapidShort.total, #[`RapidSites.localCover,`RapidShort.per]),
    (`RapidShort.bound, #[`RapidShort.total,`RapidEstimate.exception]),
    (`RapidLimit.decay, #[]),
    (`RapidLimit.grow, #[]),
    (`RapidLimit.large, #[]),
    (`RapidLimit.huge, #[]),
    (`RapidLimit.small, #[`RapidShort.bound,`RapidLimit.decay,`RapidLimit.huge]),
    (`RapidLimit.descent, #[`RapidLimit.small]),
    (`RapidWeights.unique, #[]),
    (`RapidWeights.total, #[`RapidWeights.unique]),
    (`RapidWeights.reaches, #[]),
    (`RapidWeights.mass, #[`RapidWeights.total,`RapidWeights.reaches]),
    (`RapidWeights.bound, #[`RapidWeights.total,`RapidWeights.reaches]),
    (`RapidGoal.room, #[]),
    (`RapidGoal.negligible, #[`RapidLimit.small]),
    (`RapidGoal.necessary, #[`BoundaryDensity.both,`RapidCriterion.contains,`RapidWeights.bound,`RapidGoal.negligible]),
    (`RapidGoal.sufficient, #[`RapidGoal.necessary,`RapidGoal.room]),
    (`RapidGoal.finite, #[]),
    (`RapidGoal.criterion, #[`RapidGoal.sufficient,`RapidGoal.finite])] do
    let some ci := env.find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep} for {n}"
    logInfo m!"Checked {n} {axs}"
end
end RapidGoal
