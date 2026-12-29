import StreamMiddle
namespace StreamGoal
open Finset Classical GateTest TimedClock RapidWeights StreamMiddle
noncomputable section

def sparse := ∀ D L : ℕ, 0<D → ∃ M ≥ L, ∃ H, (bits M)^12 ≤ H ∧ H ≤ 2^RapidCut.bottom (bits M) ∧
  ∃ J, D*(keep M H J D).card ≤ H

theorem sufficient (s : sparse) : ∀ x, 0<x → Converges x := by
  intro x p
  by_contra e
  obtain ⟨D,L,a,f⟩ := necessary ⟨x,p,e⟩
  obtain ⟨M,q,H,l,u,J,g⟩ := s D L a
  exact g.not_gt (f M q H l u J).2

theorem criterion : sparse ↔ ∀ x, 0<x → Converges x := by
  refine ⟨sufficient,?_⟩
  intro g D L _
  let M := L+1
  let H := (bits M)^12
  obtain ⟨J,w⟩ := stable M H
  have z : keep M H J D = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x v
    have r := (mem_filter.mp v).1
    have y := (mem_Icc.mp (mem_filter.mp r).1).1
    have q : 0<H := by unfold H bits;positivity
    exact w x r (g x (by omega))
  exact ⟨M,by unfold M;omega,H,le_rfl,LoadRate.fits _,J,by rw [z,card_empty,mul_zero];omega⟩
open Lean in
run_cmd do
  let env ← getEnv
  for (n,deps) in #[
    (`StreamEdge.pos, #[]),
    (`StreamEdge.ceiling, #[`SyracuseSmooth.one]),
    (`StreamEdge.nonneg, #[]),
    (`StreamEdge.even, #[`StreamEdge.pos]),
    (`StreamEdge.odd, #[`SyracuseBalance.balance,`SyracusePair.up]),
    (`StreamEdge.residual, #[`SyracuseBalance.balance]),
    (`StreamEdge.incoming, #[`StreamEdge.even,`StreamEdge.odd,`StreamEdge.residual]),
    (`StreamMix.compare, #[`SyracuseSmooth.repeatBound,`Erdos1135.ND.PositiveDensity.explicitSyracuseMixing_six]),
    (`StreamMix.bounds, #[]),
    (`StreamMix.address, #[]),
    (`StreamMix.room, #[]),
    (`StreamMix.variation, #[`StreamMix.compare,`StreamMix.room,`StreamMix.bounds]),
    (`StreamCost.charge, #[`StreamMix.bounds,`StreamMix.address,`StreamEdge.ceiling]),
    (`StreamCost.row, #[`StreamCost.charge,`StreamMix.variation]),
    (`StreamCost.paid, #[]),
    (`StreamCost.decay, #[]),
    (`StreamCost.budget, #[`StreamCost.paid,`StreamCost.row]),
    (`StreamFlow.collect, #[`StreamEdge.incoming]),
    (`StreamFlow.balance, #[`StreamFlow.collect,`StreamCost.budget]),
    (`StreamFlow.source, #[`StreamFlow.balance]),
    (`StreamFlow.ends, #[`SyracuseSmooth.smooth]),
    (`StreamPush.nonneg, #[]),
    (`StreamPush.mono, #[]),
    (`StreamPush.join, #[]),
    (`StreamPush.step, #[`StreamCost.budget,`StreamFlow.collect]),
    (`StreamPush.iterate, #[`StreamPush.step,`StreamPush.mono]),
    (`StreamPush.push, #[`StreamPush.iterate,`StreamPush.join]),
    (`StreamClock.grow, #[]),
    (`StreamClock.logarithm, #[]),
    (`StreamClock.row, #[]),
    (`StreamClock.span, #[`StreamClock.grow]),
    (`StreamClock.radiusBound, #[]),
    (`StreamClock.early, #[`StreamClock.radiusBound]),
    (`StreamClock.late, #[`StreamClock.radiusBound]),
    (`StreamClock.drop, #[`IslandPortRatioFutureDrop.affine]),
    (`StreamRare.frac, #[]),
    (`StreamRare.slice, #[`StreamFlow.ends,`StreamClock.drop,`StreamClock.late,`StreamRare.frac,`IslandPortRatioFutureTail.cost]),
    (`StreamRare.rangeOf, #[`StreamClock.grow]),
    (`StreamRare.upper, #[`StreamRare.rangeOf,`StreamRare.slice]),
    (`StreamRare.localRow, #[`StreamMix.compare]),
    (`StreamRare.localBound, #[`StreamRare.localRow]),
    (`StreamEntry.inject, #[`NearColumns.unique,`DeepFork.shadow]),
    (`StreamEntry.charge, #[`StreamEntry.inject,`IslandPortRatioFutureDrop.affine]),
    (`StreamEntry.price, #[`StreamEntry.charge,`SyracuseOccupation.bound]),
    (`StreamEntry.clock, #[]),
    (`StreamTransfer.persist, #[`StreamClock.span]),
    (`StreamTransfer.bill, #[`StreamEntry.clock,`StreamClock.early,`StreamTransfer.persist]),
    (`StreamTransfer.plain, #[`StreamTransfer.bill,`StreamEntry.price,`StreamRare.frac]),
    (`StreamTransfer.transfer, #[`StreamTransfer.plain,`StreamPush.push,`StreamRare.upper,`StreamRare.localBound]),
    (`StreamLimit.paidMoment, #[]),
    (`StreamLimit.decay, #[]),
    (`StreamLimit.tailBound, #[`StreamLimit.paidMoment,`StreamCost.paid]),
    (`StreamLimit.bound, #[`StreamLimit.paidMoment,`StreamLimit.tailBound]),
    (`StreamWindow.target, #[`StreamFlow.ends]),
    (`StreamWindow.shellBill, #[`StreamTransfer.transfer,`StreamWindow.target]),
    (`StreamWindow.plain, #[]),
    (`StreamWindow.estimate, #[`StreamWindow.plain,`StreamWindow.shellBill,`StreamLimit.bound]),
    (`StreamLanding.next, #[]),
    (`StreamLanding.member, #[]),
    (`StreamLanding.below, #[]),
    (`StreamLanding.full, #[`StreamWindow.estimate,`StreamLanding.next]),
    (`StreamLanding.weight, #[`StreamLanding.full,`StreamLanding.member,`RapidWeights.total]),
    (`StreamLanding.uniform, #[`StreamLanding.full,`StreamLimit.decay]),
    (`StreamScale.eventual, #[`RapidLimit.large,`RapidBudget.room]),
    (`StreamScale.scaled, #[]),
    (`StreamScale.small, #[`StreamLanding.uniform,`StreamScale.eventual,`StreamScale.scaled,`StreamLanding.member]),
    (`StreamScale.rare, #[`StreamScale.small,`LoadRate.fits]),
    (`StreamMiddle.few, #[`RapidWeights.mass]),
    (`StreamMiddle.cover, #[`RapidWeights.total]),
    (`StreamMiddle.force, #[`StreamMiddle.cover,`StreamMiddle.few,`LoadMiddle.tiny]),
    (`StreamMiddle.necessary, #[`StreamMiddle.force,`StreamScale.small,`RapidGoal.necessary]),
    (`StreamMiddle.stable, #[]),
    (`StreamMiddle.actual, #[`StreamMiddle.necessary,`StreamMiddle.stable]),
    (`StreamGoal.sufficient, #[`StreamMiddle.necessary]),
    (`StreamGoal.criterion, #[`StreamGoal.sufficient,`StreamMiddle.stable,`LoadRate.fits])] do
    let some ci := env.find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep} for {n}"
    logInfo m!"Checked {n} {axs}"
end
end StreamGoal
