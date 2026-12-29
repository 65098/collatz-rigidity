import StripPoolQuadratic
namespace ForestWindowEnergy
open StripPoolQuadratic
open GuardDualFuture ForestGateFamily GuardDualTable StripPoolAfter StripPoolClock
open StripNearTest StripPreSpan StripPoolCharge FloorVisits CrossScale Clock24 Finset
open GuardLinkTopWindow ForestLateList StripFuzzySpan StripPoolSample
noncomputable section
variable {n x y z v t u r s p q l m a b : ℕ}
open StripPoolLoss StripPoolShield StripPoolPhase StripPoolLong Classical
open StripPoolDefect


variable {W : Finset ℕ} {X Z T P J : ℕ → ℕ}
/-- Pool all collision pairs before charging the harmonic sum. -/
theorem energy (a : 2^128≤n) (z : ∀ i∈W,Z i∈shell n)
    (g : ∀ i∈W,∀ j∈W,i≠j → Shield n (Z i) (Z j))
    (L : ∀ i∈W,Landing (2^height n) (X i) (Z i) (T i))
    (H : (∑ i∈W,odds (X i) (T i))≤2^s)
    (V : Finset ℕ) (S : ℕ → Finset ℕ)
    (cover : V.biUnion S = W) (dis : Set.PairwiseDisjoint (V : Set ℕ) S)
    (w : ∀ j∈V,Aligned n (S j) X T P J) :
    (∑ j∈V, (S j).card*(S j).card) ≤ W.card+8*GuardLinkTopWindow.K n*(s+2) := by
  have inj : Set.InjOn Z W := by
    intro i u j v e
    by_contra ne
    have h := (g _ u _ v ne).1.1
    rw [e] at h
    exact h ⟨Nat.le_add_right ..,Nat.le_add_right ..⟩
  have B := StripPoolSum.total L inj H
  have q : ((∑ i∈W,bin n (X i) (T i):ℕ):ℝ)≤4*(GuardLinkTopWindow.K n:ℝ)*(s+2:ℝ) := by
    rw [Nat.cast_sum]
    apply le_trans _ (mul_le_mul_of_nonneg_left B (by positivity : (0:ℝ)≤4*GuardLinkTopWindow.K n))
    rw [mul_sum]
    apply sum_le_sum
    intro i u
    obtain ⟨h,l,_⟩ := StripPoolDefect.bound (L i u) (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (z i u)).1)
    exact (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_left l (by positivity))
  have d : (∑ i∈W,bin n (X i) (T i))≤4*GuardLinkTopWindow.K n*(s+2) := by exact_mod_cast q

  have cost (j) (h : j∈V) : (S j).card*(S j).card ≤
      (S j).card+2*(∑ i∈S j,bin n (X i) (T i)) := by
    have sub : S j⊆W := by
      rw [←cover];exact subset_biUnion_of_mem S h
    exact paid a (fun i I => z i (sub I)) (fun i I k K => g i (sub I) k (sub K))
      (fun i I => L i (sub I)) (w j h)
  have e := sum_le_sum cost
  rw [sum_add_distrib,←mul_sum,←sum_biUnion dis,←card_biUnion dis,cover] at e
  linarith only [e,d]
end
open Lean in
run_cmd do
  let n := `ForestWindowEnergy.energy
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`StripPoolSum.total, `StripPoolDefect.bound, `StripPoolQuadratic.paid,
      `Finset.sum_biUnion, `Finset.card_biUnion] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestWindowEnergy
