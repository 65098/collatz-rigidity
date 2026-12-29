import LoadMiddle
namespace LoadGoal
open Finset Classical GateTest Filter TimedClock RapidWeights LoadFiber LoadSum LoadMiddle
noncomputable section
variable {M H J D : ℕ}

theorem force (w : Window M H) (p : 4*M ≤ D*load M H J)
    (e : 2*D*(LoadMask.except M).card < M) :
    2*M ≤ D*weight M H (middle M H J D) ∧ H ≤ D*coeff (bits M)*(middle M H J D).card := by
  have h := split w J D
  have b : 2*M ≤ D*weight M H (middle M H J D) := by omega
  refine ⟨b,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0<2*M by have := w.pos;omega)
  linarith only [Nat.mul_le_mul_right H b,Nat.mul_le_mul_left D (count M H J D)]

theorem necessary (h : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ D L : ℕ, 0<D ∧ ∀ M ≥ L, ∀ H, (bits M)^12 ≤ H → H ≤ 2^RapidCut.bottom (bits M) →
      ∀ J, 2*M ≤ D*weight M H (middle M H J D) ∧ H ≤ D*coeff (bits M)*(middle M H J D).card := by
  obtain ⟨c,K,r,g⟩ := RapidGoal.necessary h
  obtain ⟨A,v⟩ := eventually_atTop.1 (negligible (2*(4*c)))
  obtain ⟨B,u⟩ := eventually_atTop.1 (RapidLimit.large.eventually (eventually_ge_atTop (2^60)))
  refine ⟨4*c,K+A+B+1,by omega,?_⟩
  intro M m H l a J
  have w : Window M H := ⟨by omega,u M (by omega),l,a⟩
  apply force w _ (v M (by omega))
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (g M (by omega) H l (ceiling w) J)

def sparse := ∀ D L : ℕ, 0<D → ∃ M ≥ L, ∃ H, (bits M)^12 ≤ H ∧ H ≤ 2^RapidCut.bottom (bits M) ∧
  ∃ J, D*coeff (bits M)*(middle M H J D).card < H

theorem sufficient (s : sparse) : ∀ x, 0<x → Converges x := by
  intro x p
  by_contra e
  obtain ⟨D,L,a,f⟩ := necessary ⟨x,p,e⟩
  obtain ⟨M,q,H,l,u,J,g⟩ := s D L a
  exact g.not_ge (f M q H l u J).2

theorem empty (a : 0<M) (g : load M H J = 0) (D : ℕ) : middle M H J D = ∅ := by
  apply eq_empty_of_forall_notMem
  intro z h
  obtain ⟨r,s,_⟩ := mem_filter.mp h
  have u : (cell M H z).card ≤ load M H J :=
    single_le_sum (f:=fun z => (cell M H z).card) (fun _ _ => Nat.zero_le _) r
  rw [show (cell M H z).card=0 by omega,zero_mul,mul_zero] at s
  exact a.not_ge s

theorem criterion : sparse ↔ ∀ x, 0<x → Converges x := by
  refine ⟨sufficient,?_⟩
  intro g D L _
  let M := L+1
  have p : 0<M := by unfold M;omega
  obtain ⟨J,w⟩ := RapidGoal.finite g M ((bits M)^12)
  refine ⟨M,by unfold M;omega,_,le_rfl,LoadRate.fits _,J,?_⟩
  rw [empty p w,card_empty,mul_zero]
  unfold bits
  positivity
open Lean in
run_cmd do
  let env ← getEnv
  for (n,deps) in #[
    (`LoadPath.certify, #[`RapidLocal.down,`RapidScale.high,`RapidSites.track]),
    (`LoadPath.lower, #[`OddCharge.ordered]),
    (`LoadPath.suffix, #[`LoadPath.lower,`GuardPeakClock.loss]),
    (`LoadPath.join, #[`LoadPath.suffix,`LandingBudget.line]),
    (`LoadPath.deviation, #[`ChargeLanding.splitOdds]),
    (`LoadPath.control, #[`LoadPath.deviation,`LoadPath.join,`RapidClock.clock]),
    (`LoadMask.row, #[`LoadPath.certify,`RapidSites.localRow]),
    (`LoadMask.budget, #[`LoadMask.row,`RapidSites.localCover,`RapidScale.money,`RapidScale.clocks]),
    (`LoadMask.bound, #[`LoadMask.budget,`RapidEstimate.exception]),
    (`LoadMask.negligible, #[`LoadMask.bound,`RapidLimit.decay]),
    (`LoadFiber.ceiling, #[`RapidSites.room]),
    (`LoadFiber.floorBound, #[`RapidBudget.room]),
    (`LoadFiber.line, #[`LoadPath.control]),
    (`LoadFiber.same, #[`LoadFiber.line,`LoadPath.lower,`LoadFiber.floorBound]),
    (`LoadFiber.width, #[`LoadFiber.same,`LoadFiber.line,`LoadFiber.ceiling]),
    (`LoadFiber.ratio, #[`LoadFiber.line,`LoadPath.lower]),
    (`LoadFiber.near, #[]),
    (`LoadFiber.narrow, #[`LoadFiber.ratio,`LoadFiber.near,`LoadFiber.line]),
    (`LoadFiber.point, #[`LoadFiber.narrow,`LoadFiber.width]),
    (`LoadSum.partition, #[`LoadFiber.point,`RapidWeights.total]),
    (`LoadSum.below, #[]),
    (`LoadSum.cap, #[]),
    (`LoadSum.bound, #[`LoadSum.partition,`LoadSum.cap]),
    (`LoadSum.positive, #[]),
    (`LoadSum.fraction, #[`LoadSum.bound,`LoadSum.positive]),
    (`LoadSum.tail, #[`LoadSum.bound]),
    (`LoadRate.growth, #[`RapidPath.logarithm,`RapidScale.clocks]),
    (`LoadRate.small, #[`LoadRate.growth,`LoadSum.fraction]),
    (`LoadRate.uniform, #[`LoadMask.negligible,`LoadRate.small,`RapidLimit.huge]),
    (`LoadRate.fits, #[`RapidPath.big]),
    (`LoadRate.mild, #[]),
    (`LoadRate.polynomial, #[`LoadRate.uniform,`LoadRate.fits,`LoadRate.mild]),
    (`LoadMiddle.tiny, #[`LoadSum.positive]),
    (`LoadMiddle.cover, #[`RapidWeights.total]),
    (`LoadMiddle.split, #[`LoadMiddle.tiny,`LoadMiddle.cover,`LoadSum.tail]),
    (`LoadMiddle.count, #[]),
    (`LoadMiddle.negligible, #[`LoadMask.negligible]),
    (`LoadGoal.force, #[`LoadMiddle.split,`LoadMiddle.count]),
    (`LoadGoal.necessary, #[`LoadGoal.force,`RapidGoal.necessary,`LoadMiddle.negligible]),
    (`LoadGoal.sufficient, #[`LoadGoal.necessary]),
    (`LoadGoal.empty, #[]),
    (`LoadGoal.criterion, #[`LoadGoal.empty,`RapidGoal.finite,`LoadGoal.sufficient,`LoadRate.fits])] do
    let some ci := env.find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep} for {n}"
    logInfo m!"Checked {n} {axs}"
end
end LoadGoal
