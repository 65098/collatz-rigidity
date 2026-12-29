import MinOrdinary
namespace MinDensity
open Finset Classical CrossScale Filter Topology TimedPrefix GateTest MinStats MinOrdinary CollatzResearch
noncomputable section

theorem frequent {P : ℕ → Prop} (h : sparse P) (c : ℕ) :
    ∀ᶠ N in atTop, c*(initial P N).card < N := by
  unfold sparse at h
  have g := h.const_mul (c:ℝ)
  rw [mul_zero] at g
  filter_upwards [g.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),eventually_gt_atTop 0] with N u p
  change (c:ℝ)*((initial P N).card/N) < 1 at u
  rw [←mul_div_assoc,div_lt_one (by positivity)] at u
  exact_mod_cast u

theorem eventual {P Q : ℕ → Prop} (h : sparse P) (g : ∀ᶠ x in atTop, Q x → P x) :
    sparse Q := by
  obtain ⟨L,f⟩ := eventually_atTop.1 g
  apply TimedMinimum.decay (F:=fun N => (initial Q N).card)
  intro c
  filter_upwards [frequent h (2*c),eventually_gt_atTop (2*c*L)] with N u a
  have r : initial Q N ⊆ range L ∪ initial P N := by
    intro x v
    obtain ⟨w,e⟩ := mem_filter.mp v
    by_cases p : L ≤ x
    · exact mem_union_right _ (mem_filter.mpr ⟨w,f x p e⟩)
    exact mem_union_left _ (mem_range.mpr (lt_of_not_ge p))
  have l := (card_le_card r).trans (card_union_le ..)
  rw [card_range] at l
  linarith only [Nat.mul_le_mul_left c l,u,a]

theorem joint : sparse (fun x => ¬ready x) := by
  apply eventual clocks
  filter_upwards [MinThreshold.tiny,eventually_gt_atTop 0] with x a p
  rintro e ⟨j,f,h⟩
  exact e ⟨j,f,firstTime p f,h,MinThreshold.window p a h⟩

theorem delayed : sparse (fun x => Converges x ∧ ¬pass x) := by
  apply TimedPrefix.subset joint
  exact fun x p h u => h.2 ((test p u).mpr h.1)

def failures (N : ℕ) := initial (fun x => ¬pass x) N
def delay (N : ℕ) := initial (fun x => Converges x ∧ ¬pass x) N

theorem failureCount (N : ℕ) : (failures N).card = badPrefix N + (delay N).card := by
  rw [←CollatzDensity.countPrefix]
  unfold CollatzPredecessorDensity.countBelow Erdos1135.Terras.natCount
  rw [Nat.count_eq_card_filter_range]
  let A := (range N).filter fun x => x ∈ CollatzPredecessorDensity.nonconvergentStarts
  have s : failures N = A ∪ delay N := by
    ext x
    have t : pass x → Converges x := fun ⟨i,_,e,_⟩ => ⟨i,e⟩
    simp only [failures,delay,initial,A,mem_union,mem_filter,mem_range,mem_Ico,CollatzDensity.badMember]
    grind
  have d : Disjoint A (delay N) := by
    apply disjoint_left.mpr
    intro x a b
    have w := (CollatzDensity.badMember x).mp (mem_filter.mp a).2
    unfold delay initial at b
    simp only [mem_filter] at b
    exact w.2 b.2.1
  rw [s,card_union_of_disjoint d]

theorem residual : Tendsto (fun N => (((failures N).card-badPrefix N:ℕ):ℝ)/N) atTop (𝓝 0) := by
  simp only [failureCount,Nat.add_sub_cancel_left]
  exact delayed

theorem equivalent : sparse (fun x => ¬pass x) ↔ ∀ x, 0<x → Converges x := by
  constructor
  · intro h
    apply DensityTargets.criterion.mp
    intro c L
    obtain ⟨N,g,q⟩ := ((eventually_gt_atTop L).and (frequent h c)).exists
    change c*(failures N).card < N at q
    rw [failureCount] at q
    exact ⟨N,g,(Nat.mul_le_mul_left c (Nat.le_add_right _ _)).trans_lt q⟩
  intro a
  exact TimedPrefix.subset delayed (fun x p e => ⟨a x p,e⟩)
open Lean in
run_cmd do
  let env ← getEnv
  for (n,deps) in #[
    (`TimedPush.start, #[]),
    (`TimedPush.shift, #[`Clock24.shifted]),
    (`TimedPush.iterate, #[`TimedPush.start,`TimedPush.shift,`StreamPush.step]),
    (`TimedPush.push, #[`TimedPush.iterate]),
    (`TimedPush.split, #[]),
    (`TimedPush.later, #[]),
    (`TimedPush.telescope, #[`TimedPush.split,`TimedPush.later,`TimedPush.push]),
    (`TimedStock.shellCap, #[`StreamFlow.ends]),
    (`TimedStock.upper, #[`TimedStock.shellCap,`TimedPush.start]),
    (`TimedStock.slice, #[`TimedStock.upper,`TimedPush.telescope,`StreamRare.upper]),
    (`TimedSlice.bill, #[`TimedPush.shift,`StreamClock.early,`StreamEntry.clock]),
    (`TimedSlice.plain, #[`TimedSlice.bill,`StreamEntry.price]),
    (`TimedSlice.bound, #[`TimedSlice.plain,`StreamRare.localBound,`TimedStock.slice,`StreamLimit.bound]),
    (`TimedSlice.choose, #[`TimedSlice.bound,`StreamLimit.decay,`StreamScale.scaled]),
    (`TimedFloor.height, #[`RapidPath.big]),
    (`TimedFloor.interval, #[]),
    (`TimedFloor.square, #[]),
    (`TimedFloor.room, #[`TimedFloor.square,`RapidLimit.grow]),
    (`TimedFloor.time, #[`TimedFloor.room]),
    (`TimedFloor.sparse, #[`TimedSlice.choose,`TimedFloor.time,`TimedFloor.interval]),
    (`TimedTight.cover, #[`RapidWeights.reaches,`RapidWeights.total,`TimedPush.shift]),
    (`TimedTight.tight, #[`TimedTight.cover,`StreamScale.small,`TimedFloor.sparse,`RapidGoal.negligible]),
    (`TimedTight.tendsto, #[`TimedTight.tight]),
    (`TimedMinimum.attain, #[`FloorUnion.least]),
    (`TimedMinimum.finite, #[`TimedMinimum.attain]),
    (`TimedMinimum.shift, #[`TimedMinimum.attain,`Clock24.shifted]),
    (`TimedMinimum.keep, #[`TimedMinimum.shift]),
    (`TimedMinimum.small, #[`TimedMinimum.keep,`TimedMinimum.finite,`TimedTight.tight]),
    (`TimedMinimum.decay, #[]),
    (`TimedMinimum.exactMin, #[`TimedMinimum.decay,`TimedMinimum.small]),
    (`TimedMinimum.allThresholds, #[]),
    (`TimedExact.hits, #[`TimedMinimum.allThresholds,`GridVisit.sound]),
    (`TimedExact.count, #[]),
    (`TimedExact.sandwich, #[`TimedExact.count,`TimedExact.hits]),
    (`TimedExact.accurate, #[`TimedExact.sandwich,`TimedMinimum.small]),
    (`TimedExact.exactRate, #[`TimedExact.accurate]),
    (`TimedExact.ifAll, #[`TimedExact.accurate]),
    (`TimedReverse.reverse, #[`TimedExact.ifAll]),
    (`TimedReverse.proportion, #[`TimedReverse.reverse,`TimedCriterion.sufficient]),
    (`TimedReverse.variance, #[`TimedReverse.proportion,`TimedCriterion.equivalence]),
    (`TimedReverse.criterion, #[`TimedExact.ifAll,`TimedCriterion.sufficient]),
    (`TimedPrefix.cut, #[]),
    (`TimedPrefix.bound, #[`TimedPrefix.cut]),
    (`TimedPrefix.lift, #[`TimedPrefix.bound,`TimedMinimum.decay]),
    (`TimedPrefix.monotone, #[]),
    (`TimedPrefix.minimum, #[`TimedPrefix.lift,`TimedMinimum.small,`TimedPrefix.monotone]),
    (`TimedPrefix.subset, #[]),
    (`TimedPrefix.late, #[`TimedPrefix.minimum,`TimedPrefix.subset]),
    (`MinArrival.geometry, #[`TimedFloor.interval]),
    (`MinArrival.subset, #[`MinArrival.geometry]),
    (`MinArrival.grows, #[]),
    (`MinArrival.thin, #[`MinArrival.grows,`TimedMinimum.small]),
    (`MinArrival.pending_mem, #[`MinArrival.geometry]),
    (`MinArrival.rescue, #[`RapidWeights.reaches]),
    (`MinArrival.obtainGood, #[`MinArrival.pending_mem,`MinArrival.rescue]),
    (`MinArrival.cover, #[`RapidWeights.total]),
    (`MinArrival.negligible, #[`MinArrival.cover,`MinArrival.thin,`StreamScale.small,`LoadMiddle.negligible,`RapidGoal.negligible]),
    (`MinArrival.firstAfter, #[`FloorUnion.least]),
    (`MinRadius.mono, #[]),
    (`MinRadius.size, #[`StreamClock.logarithm]),
    (`MinRadius.clock, #[`RapidCut.logBound,`RapidPath.logarithm]),
    (`MinRadius.dominates, #[`TimedFloor.room]),
    (`MinRadius.control, #[`MinRadius.clock,`MinRadius.size,`MinRadius.dominates]),
    (`MinDrift.driftPos, #[]),
    (`MinDrift.dlog, #[]),
    (`MinDrift.lower, #[]),
    (`MinDrift.upper, #[`LoadPath.lower]),
    (`MinDrift.estimates, #[`MinDrift.upper,`MinDrift.lower,`LoadFiber.line,`LoadFiber.floorBound]),
    (`MinDrift.extend, #[`MinDrift.driftPos,`MinDrift.dlog]),
    (`MinStats.tracePath, #[`MinArrival.obtainGood,`MinArrival.firstAfter,`MinRadius.mono,`MinDrift.estimates,`MinDrift.extend]),
    (`MinStats.restrict, #[]),
    (`MinStats.clocks, #[`MinStats.tracePath,`MinStats.restrict,`MinArrival.negligible,`MinRadius.control,`TimedPrefix.lift]),
    (`MinStats.unique, #[]),
    (`MinStats.converges, #[]),
    (`MinThreshold.margin, #[`Real.sum_range_le_log_div,`MinDrift.dlog]),
    (`MinThreshold.smallRad, #[`TimedFloor.room]),
    (`MinThreshold.height, #[]),
    (`MinThreshold.tiny, #[`MinThreshold.height,`MinThreshold.smallRad]),
    (`MinThreshold.window, #[`MinThreshold.margin,`MinDrift.driftPos]),
    (`MinOrdinary.clock, #[]),
    (`MinOrdinary.order, #[`ChargeLanding.splitOdds]),
    (`MinOrdinary.firstTime, #[`TimedClock.track,`MinOrdinary.order,`MinOrdinary.clock]),
    (`MinOrdinary.test, #[`MinStats.converges,`MinOrdinary.clock]),
    (`MinDensity.frequent, #[]),
    (`MinDensity.eventual, #[`MinDensity.frequent,`TimedMinimum.decay]),
    (`MinDensity.joint, #[`MinStats.clocks,`MinOrdinary.firstTime,`MinThreshold.tiny,`MinThreshold.window]),
    (`MinDensity.delayed, #[`MinDensity.joint,`MinOrdinary.test]),
    (`MinDensity.failureCount, #[`CollatzDensity.countPrefix,`CollatzDensity.badMember]),
    (`MinDensity.residual, #[`MinDensity.failureCount,`MinDensity.delayed]),
    (`MinDensity.equivalent, #[`MinDensity.delayed,`MinDensity.failureCount,`DensityTargets.criterion])] do
    let some ci := env.find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep} for {n}"
    logInfo m!"Checked {n} {axs}"
end
end MinDensity
