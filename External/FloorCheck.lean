import GuardPairDensity
import SideSplitDensity
import PortFrameBridge
import BranchFrameBridge
import StableDensity
import FamilyControl
import FamilyDensity
import AdjacentDensity
import CycleDensity
import ForwardDensity
import NaturalDensity
import Proofs.DyadicSampling
import PrimitivePeriodic
import Proofs.ScreenHorizon
import PrimitiveDensity
import Proofs.PrimitiveSieve
import CorridorDensity
import RootCorridorDensity
import Proofs.FiniteCorridor
import MobileLedger
import FloorRootDensity
import Proofs.FlowCover

example : FloorDensity.SparseScreen ↔ ∀ x, 0<x → GateTest.Converges x :=
  FloorDensity.equivalence

open Lean in
run_cmd do
  let env ← getEnv
  for n in #[`FloorRootDensity.shortcut, `FloorRootDensity.counted, `FloorRootDensity.shell, `FloorRootDensity.fixed,
      `FloorDensity.necessary, `FloorDensity.convergence, `FloorDensity.withFlow,
      `FloorDensity.fromFlow, `FloorDensity.equivalence] do
    let some ci := env.find? n | throwError "Missing {n}"
    unless ci.isTheorem do throwError "Not a theorem {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {axs}"
  let mut todo := #[`FloorDensity.equivalence]
  let mut seen : NameHashSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    unless (`FloorDensity).isPrefixOf n || (`CollatzDensity).isPrefixOf n do continue
    let some ci := env.find? n | throwError "Missing {n}"
    todo := todo ++ ci.getUsedConstantsAsSet.toArray
  for n in #[`CollatzPredecessorDensity.nonconvergence_positive_lower_density_of_counterexample,
      `FloorTernary.screenBound, `FloorTernary.emptyScreen, `FloorTernary.support] do
    unless seen.contains n do throwError "Missing dependency {n}"
  logInfo "Floor equivalence and dependency audit passed"

namespace CoverCertificate
open FloorBand FloorUnion FlowCover
theorem convergence
    (cert : ∀ c L : Nat, ∃ d J M H : Nat, ∃ l : List Cell,
      L≤d ∧ 2*2^d≤3^J ∧ 3^J≤6*2^d ∧ l≠[] ∧ 48*c*tree J l 0 0 < 3^J ∧
      ∀ i<2^d, Test (radius d (steps c)) (9*steps c) M (2^d+i) →
      CentralSupport.cost d (Clock24.odds (2^d+i) d) ≤ 2*c*d →
      ¬HeightGain.Safe H (CrossScale.run (2^d+i) d) → Covered J l (2^d+i)) :
    ∀ x, 0<x → GateTest.Converges x := by
  apply FloorDensity.equivalence.mp
  intro c L
  obtain ⟨d,J,M,H,l,p,q,r,h,b,t⟩ := cert c L
  refine ⟨d,J,M,H,tree J l,p,q,r,flow J l h,?_⟩
  rw [zeroScreen c d J M H l b t, Nat.mul_zero]
  exact Nat.pow_pos (by decide)

open Lean in
run_cmd do
  let axs ← collectAxioms `CoverCertificate.convergence
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {axs}"
  logInfo m!"Checked cover certificate {axs}"
end CoverCertificate

namespace SweepAudit
open FloorBand FloorRoot FloorTernary CentralSupport MobileLedger OddCharge

/-- Surviving all bounded-cost ledgers does not distinguish a counterexample
from the basin of 1.  This result deliberately has no nonconvergence premise. -/
theorem ordinaryBasin :
    ∃ c L : Nat, ∀ d≥L, ∀ J, 2*2^d≤3^J → 3^J≤6*2^d →
      ∀ w, Flow w J → ∀ (B z q W : Nat → Nat) (m : Nat),
      (∀ j<m, q j*(2*2^d)<(3*B j+4)*W j) →
      4*(8*c)*bill W m ≤ 2^d →
      3^d ≤ (51*(2*(8*c)))^3 * CentralSupport.weight d (2^d)
        (both B z q m d (single 1 w c d J)) := by
  obtain ⟨c,L,h⟩ := FloorRootDensity.shell 1 (by decide) (by decide)
  refine ⟨c,L+9*steps c+2*c+1,?_⟩
  intro d r J l t w f B z q W m size budget
  have u : d<2^d := Nat.lt_two_pow_self
  apply rootSweep B z q W m d c J 1 w (by omega) f l t _ size budget (h _ (by omega))
  intro s e
  have v : s<2^s := Nat.lt_two_pow_self
  cases s with
  | zero =>
    simp [CentralSupport.cost,CentralSupport.delta] at e
    have := Nat.le_of_mul_le_mul_right e (by omega : 0<d)
    omega
  | succ => omega

open Lean in
run_cmd do
  let axs ← collectAxioms `SweepAudit.ordinaryBasin
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {axs}"
  logInfo m!"Checked ordinary basin {axs}"
end SweepAudit

namespace CorridorAudit
open RootCorridorDensity FiniteCorridor ReverseSieve

def Candidate (a : Nat) := 1<a ∧ a%4=3 ∧ (a%3=1 ∨ a%9=5) ∧ Allowed table a

theorem obstruction (h : ∃ x, 0<x ∧ ¬GateTest.Converges x) :
    ∃ a c L : Nat, Candidate a ∧
    ∀ d≥L, ∀ J m l B z q W, Admissible c d J m l B q W →
      ∀ N, 3^d ≤ score a c d J m N l B z q := by
  obtain ⟨a,c,L,g,p,r,u⟩ := RootCorridorDensity.obstruction h
  refine ⟨a,c,L,⟨g.1,p,r,minimumAllowed g⟩,?_⟩
  intro d t J m l B z q W e N
  exact Nat.le_trans (u d t J m l B z q W e) (bound g c d J m N l B z q)

theorem convergence
    (small : ∀ a, Candidate a → ∀ c L : Nat, ∃ d J m l B z q W N, L≤d ∧
      Admissible c d J m l B q W ∧ score a c d J m N l B z q < 3^d) :
    ∀ x, 0<x → GateTest.Converges x := by
  intro x p
  apply Classical.byContradiction
  intro h
  obtain ⟨a,c,L,g,u⟩ := obstruction ⟨x,p,h⟩
  obtain ⟨d,J,m,l,B,z,q,W,N,t,e,b⟩ := small a g c L
  exact Nat.not_lt_of_ge (u d t J m l B z q W e N) b

open Lean in
run_cmd do
  for n in #[`RootCorridorDensity.obstruction, `CorridorAudit.obstruction, `CorridorAudit.convergence] do
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {axs}"
    logInfo m!"Checked {n} {axs}"
end CorridorAudit

namespace CorridorAudit
open RootCorridorDensity FiniteCorridor

def FiniteTest :=
  ∀ a, Candidate a → ∀ c L : Nat, ∃ d J m l B z q W N, L≤d ∧
    Admissible c d J m l B q W ∧ score a c d J m N l B z q < 3^d

theorem equivalence : FiniteTest ↔ ∀ x, 0<x → GateTest.Converges x := by
  refine ⟨convergence,?_⟩
  intro all a h c L
  obtain ⟨d,J,N,m,l,B,z,q,W,p,t,u⟩ :=
    CorridorDensity.characterization.mpr all a h.1 h.2.1 h.2.2.1 c L
  exact ⟨d,J,m,l,B,z,q,W,N,p,t,Nat.lt_of_le_of_lt (sharper h.1 c d J m N l B z q) u⟩

open Lean in
run_cmd do
  let axs ← collectAxioms `CorridorAudit.equivalence
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {axs}"
  logInfo m!"Checked refined corridor equivalence {axs}"
end CorridorAudit

namespace PrimitiveAudit
open PrimitiveSieve PrimitiveRoots FloorBand

theorem pressure (h : ∃ x, 0<x ∧ ¬GateTest.Converges x) :
    ∃ A L : Nat, ∀ d≥L, ∀ R, 2^(d+2) ≤ A*tally (Screen R) (2^(d+2)) := by
  obtain ⟨c,L,p⟩ := CollatzDensity.shellDensity h
  refine ⟨coeff c,L+4*c+9*steps (factor c),?_⟩
  intro d q R
  have u : d<2^d := Nat.lt_two_pow_self
  exact joint c d R (p _ (by omega)) (by omega) (by omega)

theorem convergence
    (sparse : ∀ A L : Nat, ∃ d R, L≤d ∧ A*tally (Screen R) (2^(d+2)) < 2^(d+2)) :
    ∀ x, 0<x → GateTest.Converges x := by
  intro x p
  apply Classical.byContradiction
  intro h
  obtain ⟨A,L,f⟩ := pressure ⟨x,p,h⟩
  obtain ⟨d,R,t,e⟩ := sparse A L
  exact Nat.not_lt_of_ge (f d t R) e

open Lean in
run_cmd do
  for n in #[`PrimitiveDensity.persistent, `PrimitiveDensity.characterization, `PrimitiveAudit.pressure, `PrimitiveAudit.convergence] do
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {axs}"
    logInfo m!"Checked {n} {axs}"
end PrimitiveAudit

open Lean in
run_cmd do
  let env ← getEnv
  for n in #[`ForwardDensity.necessary, `UnitDensity.existsDensity, `DyadicSampling.sampleGap, `PrimitiveTail.late, `PrimitivePeriodic.filtered, `PrimitiveAll.avoid,
      `ScreenHorizon.requiredDepth, `PrimitiveRoots.explicitBound] do
    let some ci := env.find? n | throwError "Missing {n}"
    unless ci.isTheorem do throwError "Not a theorem {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {axs}"
    logInfo m!"Checked {n} {axs}"

-- Audit both directions and require the actual predecessor-density dependency.
open Lean in
run_cmd do
  let env ← getEnv
  let mut todo := #[`CycleDensity.equivalence]
  let mut seen : NameHashSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    unless [`CycleDensity, `CycleArms, `FloorRootDensity].any (fun ns => ns.isPrefixOf n) do continue
    let some ci := env.find? n | throwError "Missing {n}"
    todo := todo ++ ci.getUsedConstantsAsSet.toArray
  for n in #[`CycleDensity.equivalence, `CycleDensity.positive, `CycleDensity.lower,
      `CycleDensity.zero, `CycleArms.strong, `CycleArms.criterion, `PairCycle.cycle,
      `FloorRootDensity.shell, `CollatzPredecessorDensity.predecessors_positive_lower_density] do
    unless seen.contains n do throwError "Missing dependency of CycleDensity.equivalence: {n}"
    let some ci := env.find? n | throwError "Missing {n}"
    unless ci.isTheorem do throwError "Not a theorem {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms in {n}: {axs}"
    logInfo m!"Checked {n} {axs}"
  logInfo "Cycle equivalence and dependency audit passed"

-- Audit both directions and require the actual predecessor-density dependency.
open Lean in
run_cmd do
  let env ← getEnv
  let mut todo := #[`AdjacentDensity.equivalence]
  let mut seen : NameHashSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    unless [`AdjacentDensity, `AdjacentCycle, `CycleArms, `FloorRootDensity].any (fun ns => ns.isPrefixOf n) do continue
    let some ci := env.find? n | throwError "Missing {n}"
    todo := todo ++ ci.getUsedConstantsAsSet.toArray
  for n in #[`AdjacentDensity.equivalence, `AdjacentDensity.positive, `AdjacentDensity.lower,
      `AdjacentDensity.zero, `AdjacentCycle.edge, `AdjacentCycle.subset, `CycleArms.rectangle, `CycleArms.criterion, `PairCycle.cycle,
      `FloorRootDensity.shell, `CollatzPredecessorDensity.predecessors_positive_lower_density] do
    unless seen.contains n do throwError "Missing dependency of AdjacentDensity.equivalence: {n}"
    let some ci := env.find? n | throwError "Missing {n}"
    unless ci.isTheorem do throwError "Not a theorem {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms in {n}: {axs}"
    logInfo m!"Checked {n} {axs}"
  logInfo "Adjacent equivalence and dependency audit passed"

-- Require both upstream density and the finite family selection proof.
open Lean in
run_cmd do
  let env ← getEnv
  let common := #[`EffectiveScale.exponential, `EffectiveScale.family,
      `EffectiveScale.fit, `MutualFamily.select, `JointPair.column, `JointDelay.total,
      `JointPair.strongOfNotBad, `TimedPair.transfer, `EffectiveScale.clear]
  let stable := #[`StableDensity.fixed, `StableDensity.baseDensity, `StableBasin.force,
      `FloorRootDensity.shell, `CollatzPredecessorDensity.predecessors_positive_lower_density,
      `ForwardFloors.retain, `SharedShell.selectShell]
  let cases := #[
    (`StableDensity.necessary, stable ++ #[`FloorRoot.minimum]),
    (`StableDensity.one, stable),
    (`FamilyDensity.necessary, #[`ForwardDensity.necessary, `PrimitiveDensity.persistent,
      `CollatzPredecessorDensity.nonconvergence_positive_lower_density_of_counterexample,
      `SharedShell.selectShell]),
    (`FamilyControl.one, #[`FamilyControl.basin, `FloorRootDensity.shell,
      `CollatzPredecessorDensity.predecessors_positive_lower_density])]
  let checks := cases.map (fun (root, required) => (root, required ++ common))
  let checks := checks.push (`StableDensity.selected,
    #[`FloorRoot.outside, `PrimitiveRoots.noGrowth, `StableEntry.protect])
  -- The frame estimate is conditional on the input mass and loss bounds.
  -- Its use of BranchDensity.source does not require BranchDensity.mass.
  let checks := checks.push (`BranchFrameBridge.mass,
    #[`BranchFrameBridge.branch, `BranchFrame.retain, `BranchFrame.bad,
      `BranchFrame.split, `ForwardFloors.uniform, `StablePrefix.branch,
      `StablePort.splice, `BranchDensity.source, `StableDensity.selected,
      `StableEntry.beginAt, `StableEntry.stable, `StableSplit.classify])
  let checks := checks.push (`PortFrameBridge.plateau,
    #[`PortFrameBridge.simultaneous, `PortFrameBridge.pushed, `PortPlateau.endpoint,
      `PortMinimum.exactJump, `BranchScale.keep, `BranchScale.base, `BranchScale.sieve,
      `ResidueBranch.base, `BranchFrame.retain, `BranchFrameBridge.branch,
      `BranchDensity.source, `StablePort.splice, `StablePrefix.branch, `PortCross.forward])
  -- Both controls use the same fork and the actual predecessor density.
  let side := #[`SideSplitDensity.splitMass, `SideSplitDensity.positive,
      `SideSplit.fork, `SideSplit.findLevel, `SideSplit.grid, `SideSplit.bypassSide,
      `PortMinimum.escapes, `UnitLift.lift, `FloorRootDensity.shell,
      `CollatzPredecessorDensity.predecessors_positive_lower_density]
  let checks := checks.push (`SideSplitDensity.ordinary, side ++ #[`SideSplit.ordinary])
  let checks := checks.push (`SideSplitDensity.cyclic, side ++ #[`TwinMinimum.sides, `StableEntry.protect])
  let checks := checks.push (`SideSplitDensity.deficit, #[`TripleAverage.add, `HubVariance.mono])
  let checks := checks.push (`GuardPairDensity.shared,
    #[`GuardPairDensity.oneSide, `GuardPair.lock, `GuardPair.firstRoot, `GuardPair.adjacent,
      `GuardFront.same, `SideSplit.fork, `SideSplitDensity.positive, `FloorRootDensity.shell,
      `CollatzPredecessorDensity.predecessors_positive_lower_density])
  for (root, required) in checks do
    let mut todo := #[root]
    let mut seen : NameHashSet := {}
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      unless [`GuardPairDensity, `GuardPair, `SideSplitDensity, `SideSplit, `PortFrameBridge, `PortPlateau, `BranchScale, `BranchFrameBridge, `BranchFrame, `BranchDensity, `StableDensity, `FamilyControl, `FloorRootDensity, `FamilyDensity, `ForwardDensity, `PrimitiveDensity, `CollatzDensity, `EffectiveScale, `JointPair].any (fun ns => ns.isPrefixOf n) do continue
      let some ci := env.find? n | throwError "Missing {n}"
      todo := todo ++ ci.getUsedConstantsAsSet.toArray
    for n in #[root] ++ required do
      unless seen.contains n do throwError "Missing dependency of {root}: {n}"
      let some ci := env.find? n | throwError "Missing {n}"
      unless ci.isTheorem do throwError "Not a theorem {n}"
      let axs ← collectAxioms n
      unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
        throwError "Unexpected axioms in {n}: {axs}"
      logInfo m!"Checked {n} {axs}"
  -- Disjointness is a consequence of Family, independent of its construction.
  let axs ← collectAxioms `EffectiveScale.disjoint
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms in EffectiveScale.disjoint: {axs}"
  logInfo m!"Checked EffectiveScale.disjoint {axs}"
  logInfo "Family density and dependency audit passed"
