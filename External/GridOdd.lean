import GridMoment
namespace GridOdd
open Finset Classical GateTest GridColumn GridAverage GridSpread GridVisit GridMoment CrossScale
noncomputable section

def timed (X J : ℕ) := (range X).filter fun x => X < 3*x ∧ x%2=1 ∧
    ∃ t ≤ J, TriplePath.C^[t] x = 1

theorem clock (x t : ℕ) : ∃ i ≤ t, TriplePath.C^[t] x = run x i ∨
    TriplePath.C^[t] x = 2*run x i := by
  induction t with
  | zero => exact ⟨0,le_rfl,Or.inl rfl⟩
  | succ t ih =>
    obtain ⟨i,p,e⟩ := ih
    rw [Function.iterate_succ_apply']
    rcases e with e|e
    · refine ⟨i+1,by omega,?_⟩
      rw [e,run]
      unfold TriplePath.C T
      split <;> omega
    · exact ⟨i,by omega,Or.inl (by rw [e];simp [TriplePath.C])⟩

def lift (M x : ℕ) := if x<M then 2*x else x

theorem transfer {M J x : ℕ} (h : x ∈ timed (2*M) J) :
    M ≤ lift M x ∧ lift M x < 2*M ∧ visits 2 (J+1) (lift M x) := by
  obtain ⟨m,g,_,t,p,e⟩ := mem_filter.mp h
  have v := mem_range.mp m
  obtain ⟨i,l,b⟩ := clock x t
  have w : run x i=1 := by omega
  unfold lift
  split
  · refine ⟨by omega,by omega,1+i,by omega,?_⟩
    rw [Clock24.shifted,show run (2*x) 1=x by simp [run,T],w]
    decide
  · exact ⟨by omega,by omega,i,by omega,by omega⟩

theorem shell (M J : ℕ) : (timed (2*M) J).card ≤
    ∑ i ∈ range M, if visits 2 (J+1) (M+i) then 1 else 0 := by
  rw [←sum_filter,sum_const,smul_eq_mul,mul_one]
  apply card_le_card_of_injOn (fun x => lift M x-M)
  · intro x h
    obtain ⟨a,b,c⟩ := transfer h
    dsimp only
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by rw [Nat.add_sub_of_le a];exact c⟩
  · intro x h y g e
    have a := (transfer h).1
    have b := (transfer g).1
    have c := (mem_filter.mp h).2.2.1
    have d := (mem_filter.mp g).2.2.1
    dsimp only at e
    have t : lift M x = lift M y := by omega
    unfold lift at t
    split_ifs at t <;> omega

theorem mean {D N r J : ℕ} (p : 0<D) (a : D ≤ N*W r)
    (h : 2*(N*W r)/D ≤ (timed (2*(N*W r)) J).card) :
    2*(N*W r) ≤ 2*D*∑ i ∈ range N, samples 2 (J+1) r N i := by
  have b := h.trans (shell _ _)
  rw [blocks] at b
  have e (i j : ℕ) : N*W r+(i*W r+j) = entry r (N+i) j := by unfold entry W;ring
  simp only [e] at b
  have g := Nat.mul_le_mul_left D b
  have f := Nat.mod_add_div (2*(N*W r)) D
  have v := Nat.mod_lt (2*(N*W r)) p
  unfold samples hits
  rw [mul_assoc]
  omega

theorem sufficient {D : ℕ} (p : 0<D) (small : ∀ d L : ℕ, 0<d → ∃ J B r N : ℕ,
    6152*d*(2*D) ≤ B ∧ L ≤ r ∧ L ≤ N ∧ size (B*r) ≤ N ∧
    2*(N*W r)/D ≤ (timed (2*(N*W r)) J).card ∧
    d*(2*D)^2*spread N (samples 2 (J+1) r N) < (N*W r)^2) :
    ∀ x, 0<x → Converges x := by
  apply GridMoment.sufficient
  intro d L h
  obtain ⟨J,B,r,N,b,a,c,l,t,g⟩ := small d (L+D) h
  have k : checked 2 := by
    intro y u w
    exact ⟨0,show y=1 by omega⟩
  have s : D ≤ N*W r := (show D ≤ N by omega).trans
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  exact ⟨2,J+1,2*D,B,r,N,k,by omega,b,by omega,by omega,l,mean p s t,g⟩
open Lean in
run_cmd do
  let env ← getEnv
  for (n,deps) in #[
    (`GridRate.segment, #[`FuseCount.count,`WordCover.reach]),
    (`GridRate.uniform, #[`GridRate.segment,`FuseWarm.wide]),
    (`GridColumn.small, #[`IslandPortRatioFutureDrop.affine]),
    (`GridColumn.pay, #[`GridRate.uniform]),
    (`GridColumn.scaled, #[]),
    (`GridColumn.column, #[`DeepFork.shadow,`GridColumn.pay,`GridColumn.small]),
    (`GridAverage.deviation, #[`CentralSupport.variance]),
    (`GridAverage.average, #[`GridColumn.column,`GridAverage.deviation]),
    (`GridAverage.bounded, #[]),
    (`GridAverage.point, #[]),
    (`GridAverage.mixed, #[`GridAverage.average,`GridAverage.point]),
    (`GridSpread.identity, #[]),
    (`GridSpread.split, #[`GridSpread.identity]),
    (`GridSpread.blocks, #[]),
    (`GridSpread.tallySum, #[]),
    (`GridSpread.partition, #[`GridSpread.blocks,`GridSpread.tallySum]),
    (`GridCriterion.charge, #[`GridSpread.split]),
    (`GridCriterion.necessary, #[`BoundaryDensity.both,`GridAverage.mixed,`GridCriterion.charge,`GridSpread.partition]),
    (`GridCriterion.sufficient, #[`GridCriterion.necessary]),
    (`GridVisit.sound, #[`WordCover.reach]),
    (`GridVisit.cap, #[`GridVisit.sound]),
    (`GridVisit.localBound, #[`GridVisit.cap]),
    (`GridVisit.upper, #[`GridAverage.mixed,`GridVisit.localBound]),
    (`GridVisit.necessary, #[`BoundaryDensity.both,`GridVisit.upper,`GridSpread.partition]),
    (`GridVisit.sufficient, #[`GridVisit.necessary]),
    (`GridMoment.pair, #[]),
    (`GridMoment.one, #[`GridMoment.pair]),
    (`GridMoment.estimate, #[`GridMoment.one]),
    (`GridMoment.necessary, #[`GridMoment.estimate,`GridVisit.necessary]),
    (`GridMoment.sufficient, #[`GridMoment.necessary]),
    (`GridOdd.clock, #[]),
    (`GridOdd.transfer, #[`GridOdd.clock]),
    (`GridOdd.shell, #[`GridOdd.transfer]),
    (`GridOdd.mean, #[`GridOdd.shell,`GridSpread.blocks]),
    (`GridOdd.sufficient, #[`GridOdd.mean,`GridMoment.sufficient])] do
    let some ci := env.find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep} for {n}"
    logInfo m!"Checked {n} {axs}"
end
end GridOdd
