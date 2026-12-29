import ResidueAverage
namespace ResidueReverse
open Finset Classical NearLanding Clock24 ResidueLoad ResidueClip ResidueBand
open ResidueImage ResidueHarmonic
noncomputable section
variable {k n D C M Q m s : ℕ} {J : ℕ → ℕ}

private theorem reciprocal {x y q t : ℝ} (h : 1 ≤ q*t*x)
    (p : 0 ≤ q*x) (b : 0 < y) (w : t ≤ 2*y) : 1/y ≤ 2*q*x := by
  rw [div_le_iff₀ b]
  linarith only [h,mul_le_mul_of_nonneg_left w p]

theorem nonneg (A : Family) (B : Finset ℕ) (s : ℕ) (r : SyracuseBalance.Z s) :
    0 ≤ load A B s r := by
  apply sum_nonneg
  intro _ _
  positivity

theorem blockUpper (d : k*k+k ≤ n) (u : M ≤ k) (S : s ∈ band n k M) :
    ∑ y ∈ block n k D C J Q m s, 1/(y:ℝ) ≤
      2*Q*∑ r, load (clean n k D C J) (cuts n k) s r := by
  let U := kept (clean n k D C J) (cuts n k) Q m s
  have e : ∀ r ∈ U, 1/(r.val:ℝ) ≤ 2*Q*load (clean n k D C J) (cuts n k) s r := by
    intro r R
    have h := (mem_filter.mp R).2.1
    have Y : r.val ∈ block n k D C J Q m s := mem_image.mpr ⟨r,R,rfl⟩
    obtain ⟨l,_,_⟩ := interval d u S Y
    have a : 0 < 3^s := by positivity
    have b : 0 < r.val := by omega
    have w : (3:ℝ)^s ≤ 2*r.val := by exact_mod_cast l
    exact reciprocal h (mul_nonneg (Nat.cast_nonneg _) (nonneg ..)) (by exact_mod_cast b) w
  unfold block
  rw [sum_image (ZMod.val_injective _).injOn,mul_sum]
  apply (sum_le_sum e).trans
  apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
  intro r _ _
  exact mul_nonneg (by positivity) (nonneg ..)

theorem allLoads (A : Family) (B U : Finset ℕ) :
    ∑ s ∈ U, ∑ r, load A B s r ≤ ∑ b ∈ B, ((A b).card:ℝ)/2^b := by
  unfold load
  simp_rw [show ∀ s, (∑ r, ∑ b ∈ B, ((fiber A b s r).card:ℝ)/2^b) =
    ∑ b ∈ B, ∑ r, ((fiber A b s r).card:ℝ)/2^b from fun s => sum_comm,ResidueLoad.line]
  rw [sum_comm]
  apply sum_le_sum
  intro b _
  rw [←sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have t := sum_fiberwise_of_maps_to (s:=(A b).filter (fun z => odds z b ∈ U))
    (t:=U) (g:=fun z => odds z b) (fun _ a => (mem_filter.mp a).2) (fun _ => (1:ℝ))
  rw [sum_const,nsmul_eq_mul,mul_one] at t
  apply le_trans _ (Nat.cast_le.mpr (card_filter_le (A b) (fun z => odds z b ∈ U)))
  rw [←t]
  apply sum_le_sum
  intro s S
  have eq : ((A b).filter (fun z => odds z b ∈ U)).filter (fun z => odds z b = s) =
      (A b).filter (fun z => odds z b = s) := by
    ext z
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ S⟩,h.2⟩⟩
  simp [eq]

theorem reverse (d : k*k+k ≤ n) (u : M ≤ k) :
    mass n k D C J M Q m ≤ 2*Q*total (clean n k D C J) n k := by
  unfold mass pool
  rw [sum_biUnion (separated d u)]
  apply (sum_le_sum (fun _ h => blockUpper d u h)).trans
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (allLoads ..) (by positivity)

open Lean in
run_cmd do
  let env ← getEnv
  for (n,deps) in #[
    (`ResidueLoad.charge, #[`DeepFork.shadow]),
    (`ResidueLoad.price, #[`ResidueLoad.charge,`SyracuseOccupation.bound]),
    (`ResidueLoad.line, #[]),
    (`ResidueClip.excess, #[`ResidueLoad.price,`SyracuseSmooth.one]),
    (`ResidueClip.upper, #[`ResidueClip.excess]),
    (`ResidueBand.width, #[]),
    (`ResidueBand.inside, #[]),
    (`ResidueBand.row, #[`ResidueLoad.line,`StoppedVariance.maximal,`ResidueBand.inside]),
    (`ResidueBand.estimate, #[`ResidueBand.row,`ResidueClip.upper]),
    (`ResidueBudget.choose, #[`SyracuseWindow.absorb]),
    (`ResidueBudget.extract, #[`ResidueBand.width,`ResidueBand.estimate]),
    (`ResidueBridge.bounded, #[`FluxSites.sub]),
    (`ResidueBridge.genuine, #[`ResidueBridge.bounded]),
    (`ResidueBridge.pendingCover, #[`WordCover.reach]),
    (`ResidueBridge.lower, #[`FluxCertificate.lower,`FluxCertificate.finish]),
    (`ResidueBridge.necessary, #[`ResidueBridge.lower,`ResidueBudget.choose,`ResidueBudget.extract]),
    (`ResidueBridge.transfer, #[`ResidueBudget.extract]),
    (`ResidueDecode.upper, #[`IslandPortRatioFutureDrop.affine,`ChargeLanding.splitOdds,`Clock24.shifted]),
    (`ResidueDecode.decode, #[`OddCharge.ordered,`ResidueDecode.upper]),
    (`ResidueDecode.unique, #[]),
    (`ResidueDecode.large, #[]),
    (`ResidueDecode.trim, #[]),
    (`ResidueImage.bounded, #[`ResidueBridge.bounded]),
    (`ResidueImage.trimLower, #[`ResidueDecode.trim]),
    (`ResidueImage.exactValue, #[`ResidueDecode.decode,`ResidueDecode.large]),
    (`ResidueImage.witness, #[]),
    (`ResidueImage.interval, #[`ResidueImage.exactValue,`ResidueImage.witness]),
    (`ResidueHarmonic.compare, #[`ResidueHarmonic.separated,`ResidueImage.interval]),
    (`ResidueHarmonic.finite, #[`ResidueHarmonic.compare,`ResidueImage.trimLower,`ResidueBudget.extract]),
    (`ResidueHarmonic.sufficient, #[`ResidueHarmonic.finite]),
    (`ResidueHarmonic.empty, #[`FluxHeight.finiteHeight,`ResidueImage.interval]),
    (`ResidueHarmonic.criterion, #[`FluxRemainder.criterion,`ResidueHarmonic.sufficient,`ResidueHarmonic.empty]),
    (`ResidueAverage.cleanTotal, #[`ResidueHarmonic.compare,`ResidueBand.estimate]),
    (`ResidueAverage.best, #[`ResidueAverage.cleanTotal,`ResidueDecode.trim]),
    (`ResidueAverage.upper, #[`ResidueAverage.best,`FluxRemainder.scaled]),
    (`ResidueHarmonic.separated, #[`ResidueDecode.unique,`ResidueImage.interval]),
    (`ResidueReverse.nonneg, #[]),
    (`ResidueReverse.blockUpper, #[`ResidueImage.interval,`ResidueReverse.nonneg]),
    (`ResidueReverse.allLoads, #[`ResidueLoad.line]),
    (`ResidueReverse.reverse, #[`ResidueHarmonic.separated,`ResidueReverse.blockUpper,`ResidueReverse.allLoads])] do
    let some ci := env.find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep} for {n}"
    logInfo m!"Checked {n} {axs}"
end
end ResidueReverse
