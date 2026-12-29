import NetReserve
namespace NetGoal
open Finset Classical NetBad NetGraph NetReserve NetFinite GateTest CollatzResearch Filter Topology
noncomputable section

def U (k : ℕ) := opt (threshold k) + reserve k + reserve (k+1)

theorem step {k : ℕ} (p : 1 ≤ k) : U (k+1) ≤ U k := by
  unfold U
  linarith only [increment p,drop p,drop (by omega : 1≤k+1)]

theorem decreasing {k j : ℕ} (p : 1 ≤ k) (a : k ≤ j) : U j ≤ U k := by
  induction j, a using Nat.le_induction with
  | base => exact le_rfl
  | succ j a ih => exact (step (p.trans a)).trans ih

theorem limit : Tendsto U atTop (𝓝 F) := by
  have l : Tendsto threshold atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro k
    change k ≤ 2*2^(4*k)
    have : 4*k < 2^(4*k) := Nat.lt_two_pow_self
    omega
  have d : Tendsto (fun k : ℕ => k+1) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_succ k) tendsto_id
  simpa only [add_zero] using ((NetCompact.limit.comp l).add (NetReserve.decay)).add (NetReserve.decay.comp d)

theorem safe {k : ℕ} (p : 1 ≤ k) : F ≤ U k := by
  apply le_of_tendsto limit
  filter_upwards [eventually_ge_atTop k] with j a
  exact decreasing p a

theorem density {k : ℕ} (p : 1 ≤ k) {ε : ℝ} (v : 0<ε) :
    ∀ᶠ N : ℕ in atTop, (badPrefix N:ℝ)/N < 8*U k+ε := by
  filter_upwards [NetBad.density v] with N a
  linarith only [a.2,safe p]

theorem necessary (e : ∃ x, E x) : ∃ c : ℕ, ∀ k ≥ 1, 1 ≤ 8*c*U k := by
  obtain ⟨c,L,h⟩ := CollatzDensity.density e
  exact ⟨c,fun _ p => (NetBad.lower h).trans
    (mul_le_mul_of_nonneg_left (safe p) (by positivity))⟩

theorem criterion : (∀ ε : ℝ, 0<ε → ∃ k ≥ 1, U k < ε) ↔ ∀ x, 0<x → Converges x := by
  rw [←NetBad.equivalent]
  constructor
  · intro h
    by_contra! a
    obtain ⟨_,p,v⟩ := h F a
    exact v.not_ge (safe p)
  intro h ε p
  exact ((eventually_ge_atTop 1).and (limit.eventually_lt_const (h.trans_lt p))).exists
open Lean in
run_cmd do
  let env ← getEnv
  for (n,deps) in #[
    (`NetCharge.parent, #[]),
    (`NetCharge.inverse, #[`NetCharge.parent]),
    (`NetCharge.zero, #[`NetCharge.parent]),
    (`NetCharge.account, #[`NetCharge.parent]),
    (`NetCharge.upper, #[`NetCharge.account,`StreamPush.step,`NetCharge.inverse]),
    (`NetCharge.lower, #[`NetCharge.account,`NetCharge.inverse,`TimedStock.shellCap]),
    (`NetSum.ceiling, #[`NetCharge.upper]),
    (`NetSum.absolute, #[`NetCharge.lower,`NetSum.ceiling]),
    (`NetSum.paid, #[`NetSum.absolute]),
    (`NetSum.small, #[`NetSum.paid,`NetCharge.upper]),
    (`NetTree.entry, #[`NetCharge.inverse,`Clock24.shifted]),
    (`NetTree.margin, #[`NetSum.paid]),
    (`NetTree.installment, #[`StreamClock.grow,`NetTree.entry]),
    (`NetTree.growth, #[`NetTree.installment,`NetCharge.account]),
    (`NetTree.push, #[`NetTree.growth,`NetTree.entry,`StreamPush.mono]),
    (`NetPeriod.bounded, #[]),
    (`NetPeriod.parity, #[`NetPeriod.bounded]),
    (`NetPeriod.total, #[]),
    (`NetPeriod.fixed, #[`NetPeriod.parity,`NetPeriod.total]),
    (`NetShift.weight, #[]),
    (`NetShift.stable, #[]),
    (`NetShift.changeBound, #[`NetShift.stable,`NetShift.weight]),
    (`NetShift.mismatch, #[`TimedShift.full]),
    (`NetShift.variation, #[`NetShift.mismatch,`NetShift.changeBound]),
    (`NetAverage.summation, #[`NetShift.variation,`NetShift.weight]),
    (`NetAverage.cancel, #[`NetAverage.summation,`FuseLimit.limit]),
    (`NetAverage.average, #[`NetAverage.cancel]),
    (`NetMix.diff, #[`StreamMix.compare,`StreamClock.logarithm]),
    (`NetMix.coarse, #[`NetMix.diff,`StreamClock.row]),
    (`NetMix.half, #[`NetMix.coarse,`StreamCost.paid,`NetAverage.average,`NetPeriod.fixed]),
    (`NetCut.flow, #[`NetCharge.account,`NetCharge.inverse]),
    (`NetCut.limit, #[`NetSum.paid,`NetCut.flow,`NetMix.half]),
    (`NetCut.twice, #[]),
    (`NetCut.harmonic, #[`NetPeriod.parity,`NetAverage.average,`NetCut.limit,`NetCut.twice]),
    (`NetCount.rangeBound, #[]),
    (`NetCount.split, #[]),
    (`NetCount.pad, #[`NetCount.split]),
    (`NetCount.localCount, #[`NetCount.split]),
    (`NetCount.sign, #[`NetCut.harmonic]),
    (`NetCount.interval, #[`NetCount.localCount,`NetCut.harmonic]),
    (`NetBounds.linear, #[`NetCount.sign,`NetCount.interval,`NetCount.rangeBound,`NetCount.pad]),
    (`NetBounds.density, #[`NetBounds.linear]),
    (`NetBad.stable, #[`WordCover.reach]),
    (`NetBad.count, #[`CollatzDensity.countPrefix,`CollatzDensity.badMember]),
    (`NetBad.density, #[`NetBounds.density,`NetBad.stable,`NetBad.count]),
    (`NetBad.lower, #[`NetBad.density]),
    (`NetBad.positive, #[`CollatzDensity.density,`NetBad.lower]),
    (`NetBad.equivalent, #[`NetBad.positive]),
    (`NetBad.minimum, #[`NetBad.density,`NetSum.small]),
    (`NetFinite.contains, #[]),
    (`NetFinite.tested, #[`NetFinite.contains]),
    (`NetFinite.limit, #[`NetFinite.tested,`NetSum.absolute]),
    (`NetFinite.remainder, #[`NetSum.paid,`NetCharge.upper]),
    (`NetFinite.criterion, #[`NetBad.equivalent,`NetFinite.limit]),
    (`NetPool.group, #[]),
    (`NetPool.upper, #[`NetPool.group]),
    (`NetPool.sharp, #[`NetPool.group]),
    (`NetPool.closed, #[]),
    (`NetPool.later, #[`NetPool.sharp,`NetPool.upper,`NetPool.closed]),
    (`NetPool.safe, #[`NetPool.upper,`NetShift.stable,`NetBad.stable]),
    (`NetGraph.member, #[]),
    (`NetGraph.best, #[`NetGraph.member]),
    (`NetGraph.feasible, #[`NetGraph.best]),
    (`NetGraph.dominates, #[`NetGraph.best]),
    (`NetGraph.realSet, #[`NetBad.stable]),
    (`NetGraph.safe, #[`NetGraph.dominates,`NetFinite.remainder,`NetGraph.realSet]),
    (`NetGraph.endpoint, #[`NetFinite.remainder,`NetPool.safe]),
    (`NetGraph.boundary, #[`NetCharge.account,`NetCharge.inverse]),
    (`NetCompact.monotone, #[`NetBad.stable,`NetCount.sign,`NetSum.paid]),
    (`NetCompact.extract, #[`NetGraph.feasible,`NetShift.stable]),
    (`NetCompact.continuity, #[`NetSum.absolute]),
    (`NetCompact.upper, #[`NetCompact.extract,`NetCompact.continuity,`NetCompact.monotone]),
    (`NetCompact.limit, #[`NetCompact.upper,`NetSum.paid,`NetGraph.dominates,`NetGraph.realSet]),
    (`NetReserve.drop, #[]),
    (`NetReserve.decay, #[]),
    (`NetReserve.ringCost, #[`StreamCost.row,`NetCharge.account,`StreamFlow.collect]),
    (`NetReserve.increment, #[`NetReserve.ringCost,`NetGraph.dominates,`NetGraph.feasible]),
    (`NetGoal.step, #[`NetReserve.increment,`NetReserve.drop]),
    (`NetGoal.decreasing, #[`NetGoal.step]),
    (`NetGoal.limit, #[`NetCompact.limit,`NetReserve.decay]),
    (`NetGoal.safe, #[`NetGoal.limit,`NetGoal.decreasing]),
    (`NetGoal.density, #[`NetBad.density,`NetGoal.safe]),
    (`NetGoal.necessary, #[`CollatzDensity.density,`NetBad.lower,`NetGoal.safe]),
    (`NetGoal.criterion, #[`NetBad.equivalent,`NetGoal.safe,`NetGoal.limit])] do
    let some ci := env.find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep} for {n}"
    logInfo m!"Checked {n} {axs}"
end
end NetGoal
