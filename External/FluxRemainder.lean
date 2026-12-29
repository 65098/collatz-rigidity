import FluxDescent
namespace FluxRemainder
open Finset Classical NearLanding NearSites FluxSites FluxHeight HeightGain
open FluxExcursion FluxDescent CrossScale FluxCertificate
noncomputable section
variable {n k H b D C A : ℕ}

/-- Keep exactly the unverified endpoints below the new threshold,
    counted by the distinct starting sites that lead to them. -/
def rest (n k H b D C : ℕ) := (selected n k 0 b D C).filter fun z =>
  run z b ≤ 2^(b-b/8+1) ∧ ¬ Safe H (run z b)

theorem upper (p : 2 ≤ H) (v : 2*A*2^b ≤ H) :
    (left n k H b D C).card ≤ (rest n k H b D C).card + (peaks A b).card + (slow b).card := by
  have u : left n k H b D C ⊆ (rest n k H b D C ∪ peaks A b) ∪ slow b := by
    intro z Z
    obtain ⟨S,g⟩ := mem_filter.mp Z
    obtain ⟨l,h⟩ := mem_Icc.mp (mem_filter.mp (sub _ _ _ _ _ _ S)).1
    have i : z ∈ Ico 1 (1+2^b) := mem_Ico.mpr ⟨(Nat.two_pow_pos _).trans_le l, by omega⟩
    by_cases a : z ∈ slow b
    · exact mem_union_right _ a
    apply mem_union_left
    by_cases e : z ∈ peaks A b
    · exact mem_union_right _ e
    apply mem_union_left
    have s := safePrefix H z b p (fun _ I => (safePath i e I).trans v)
    exact mem_filter.mpr ⟨S,down i a,fun u => g (s.mpr u)⟩
  exact ((card_le_card u).trans (card_union_le ..)).trans (Nat.add_le_add_right (card_union_le ..) _)

theorem scaled (p : 2 ≤ H) (v : 2*A*2^b ≤ H) (w : 225*A ≤ b) :
    A*(left n k H b D C).card ≤ A*(rest n k H b D C).card + 2*2^b := by
  have f := Nat.mul_le_mul_left A (upper (n:=n) (k:=k) (D:=D) (C:=C) p v)
  linarith only [f,maximal A b,small w]

theorem reverse (p : 2 ≤ H) : rest n k H b D C ⊆ left n k H b D C := by
  intro z Z
  obtain ⟨S,_,g⟩ := mem_filter.mp Z
  exact mem_filter.mpr ⟨S,fun f => g (WordCover.frontAll p f b)⟩

/-- Only the smaller endpoints need be checked. The input height J
    has no lower bound coming from the original scale b. -/
def Bound := ∀ D C L : ℕ, ∃ n k : ℕ, L < k ∧ k*k+k ≤ n ∧
  ∃ b ∈ cuts n k, 225*(16*C+1) ≤ b ∧
    ∃ J : ℕ, 8*C*(rest n k J b D C).card < 2^b

theorem sufficient (f : Bound) : FluxCertificate.Bound := by
  intro D C L
  obtain ⟨n,k,l,d,b,B,w,J,u⟩ := f D C L
  let A := 16*C+1
  let H := 2*A*2^b + J + 2
  have p : 2 ≤ H := by unfold H;omega
  have v : 2*A*2^b ≤ H := by unfold H;omega
  have a : rest n k H b D C ⊆ rest n k J b D C := by
    intro z Z
    obtain ⟨S,h,g⟩ := mem_filter.mp Z
    exact mem_filter.mpr ⟨S,h,fun e => g (monoHeight (by unfold H;omega : J ≤ H) e)⟩
  refine ⟨n,k,l,d,b,B,H,p,?_⟩
  have q := scaled (n:=n) (k:=k) (C:=C) (D:=D) p v w
  have s := (Nat.mul_le_mul_left (8*C) (card_le_card a)).trans_lt u
  apply Nat.lt_of_mul_lt_mul_left (a:=A)
  unfold A at *
  linarith only [Nat.mul_le_mul_left (4*C) q,Nat.mul_lt_mul_of_pos_left s
    (by omega : 0 < 16*C+1),Nat.two_pow_pos b]

theorem criterion : Bound ↔ ∀ x, 0 < x → GateTest.Converges x := by
  refine ⟨fun f => FluxCertificate.criterion.mp (sufficient f),?_⟩
  intro h D C L
  let k := L+1
  let n := k*k+k+225*(16*C+1)
  let b := 100*n-k
  obtain ⟨J,_,u⟩ := finiteHeight (2^(b-b/8+1))
  have empty : rest n k J b D C = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z Z
    obtain ⟨S,a,g⟩ := mem_filter.mp Z
    have l := (mem_Icc.mp (mem_filter.mp (sub _ _ _ _ _ _ S)).1).1
    exact g (u _ a (h _ (GateTest.pos _ _ ((Nat.two_pow_pos _).trans_le l))))
  exact ⟨n,k,Nat.lt_succ_self _,Nat.le_add_right ..,b,mem_Icc.mpr (by unfold b;omega),
    by unfold b n;omega,J,by rw [empty,card_empty,mul_zero];exact Nat.two_pow_pos _⟩

open Lean in
run_cmd do
  let env ← getEnv
  for (n,deps) in #[
    (`LandingFlux.mass, #[`SyracuseLift.mass,`StoppedVariance.maximal]),
    (`LandingFlux.reached, #[`LandingFlux.late,`SyracuseLift.embed,`SyracuseReach.descent19]),
    (`FluxPrice.point, #[`FluxPrice.pay,`FluxPrice.bound]),
    (`FluxPrice.bound, #[`SyracusePool.sumInc,`SyracuseOccupation.bound]),
    (`FluxFloor.charge, #[`LandingFlux.reached]),
    (`FluxFloor.floor, #[`FluxFloor.charge]),
    (`FluxFloor.necessary, #[`FluxFloor.floor,`LandingFlux.mass,`PooledSource.frequent,`CollatzDensity.shellDensity]),
    (`FluxTrim.large, #[`FluxPrice.point,`SyracuseSmooth.smooth]),
    (`FluxTrim.upper, #[`FluxTrim.line]),
    (`FluxCriterion.extract, #[`FluxTrim.upper]),
    (`FluxCriterion.necessary, #[`FluxCriterion.extract,`FluxFloor.necessary]),
    (`FluxLoss.budget, #[`FluxLoss.split]),
    (`FluxClock.size, #[`FluxClock.order]),
    (`FluxClock.cover, #[`FluxClock.line]),
    (`FluxPeak.unpaid, #[`FluxClock.cover,`FluxClock.size]),
    (`FluxPeak.absorb, #[`FluxLoss.budget]),
    (`FluxPeak.extract, #[`FluxPeak.compare,`FluxPeak.absorb]),
    (`FluxPeak.necessary, #[`FluxPeak.extract,`FluxCriterion.necessary]),
    (`FluxSites.dense, #[`FluxSites.countEq]),
    (`FluxSites.unit, #[`FloorRoot.unitAfter]),
    (`FluxSites.witness, #[`FluxSites.levels]),
    (`FluxHeight.stable, #[`FluxHeight.siteEq,`FluxHeight.rowEq]),
    (`FluxHeight.stabilize, #[`FluxHeight.stable,`FluxHeight.finiteHeight,`NearSites.miss]),
    (`FluxObstruction.full, #[`PooledSource.rare,`CentralSupport.variance,`TernaryBand.band]),
    (`FluxObstruction.denseLow, #[`FluxObstruction.full,`FluxFloor.floor,`FluxCriterion.extract,`FluxPeak.extract,`FluxSites.dense]),
    (`FluxGoal.necessary, #[`FluxPeak.necessary,`FluxSites.dense]),
    (`FluxGoal.equivalence, #[`FluxGoal.sufficient,`FluxGoal.exactTest]),
    (`FluxCertificate.criterion, #[`FluxCertificate.compare,`FluxGoal.equivalence]),
    (`FluxCertificate.heightWall, #[`FluxObstruction.denseLow]),
    (`FluxCertificate.lower, #[`FluxGoal.necessary,`FluxHeight.stabilize]),
    (`FluxExcursion.maximal, #[`FluxExcursion.block]),
    (`FluxDescent.small, #[`FluxDescent.tail]),
    (`FluxDescent.down, #[`IslandPortRatioFutureDrop.affine]),
    (`FluxRemainder.upper, #[`FluxExcursion.safePath,`FluxDescent.down,`HeightGain.safePrefix]),
    (`FluxRemainder.scaled, #[`FluxRemainder.upper,`FluxExcursion.maximal,`FluxDescent.small]),
    (`FluxRemainder.sufficient, #[`FluxRemainder.scaled]),
    (`FluxRemainder.criterion, #[`FluxRemainder.sufficient,`FluxCertificate.criterion])] do
    let some ci := env.find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep} for {n}"
    logInfo m!"Checked {n} {axs}"
end
end FluxRemainder
