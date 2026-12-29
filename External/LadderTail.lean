import IslandLadder

namespace LadderTail
open GuardRunStack GuardArmStrip Filter PrimitiveRoots

def failure (h : ℕ) := IslandLadder.Fail (h/2048) h

noncomputable def tailMass (T L : ℕ) :=
  ∑ h ∈ Finset.range (T+2), if 5*T ≤ 23*h then
    rate (fun j x => 2^j ≤ x ∧ Strip T L x) h else 0

theorem cutoff (s : Summable (rate failure)) {N T : ℕ}
    (a : 2^24 ≤ N) (l : 23*N ≤ 5*T) (L : ℕ) :
    tailMass T L ≤ ∑' i : ℕ, rate failure (i+N) := by
  unfold tailMass
  rw [← Finset.sum_filter]
  let A := (Finset.range (T+2)).filter (fun h => 5*T ≤ 23*h)
  have lo {h : ℕ} (p : h ∈ A) : N ≤ h := by
    have b := (Finset.mem_filter.mp p).2
    omega
  have inj : Set.InjOn (fun h : ℕ => h-N) (A : Set ℕ) := by
    intro i u j v e
    have := lo u
    have := lo v
    dsimp at e
    omega
  have v := ((summable_nat_add_iff N).mpr s).sum_le_tsum
    (A.image (fun h => h-N)) (fun _ _ => by unfold rate; positivity)
  rw [Finset.sum_image inj] at v
  apply le_trans _ v
  apply Finset.sum_le_sum
  intro h u
  rw [Nat.sub_add_cancel (lo u)]
  unfold rate
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  unfold tally
  apply HubVariance.mono
  intro x _
  by_cases p : 2^h ≤ x ∧ Strip T L x
  · have b : failure h x := by
      by_contra g
      exact (Finset.mem_filter.mp u).2.not_gt (IslandLadder.late (a.trans (lo u)) p.1 g p.2)
    simp [WordCover.bit,p,b]
  simp [WordCover.bit,p]

theorem vanishing (s : Summable (rate failure)) (ε : ℝ) (p : 0<ε) :
    ∀ᶠ T in atTop, ∀ L, tailMass T L < ε := by
  obtain ⟨n,r⟩ := eventually_atTop.1
    ((tendsto_sum_nat_add (rate failure)).eventually (gt_mem_nhds p))
  let N := max (2^24) n
  filter_upwards [eventually_ge_atTop (23*N)] with T l
  intro L
  exact (cutoff s (N:=N) (T:=T) (le_max_left _ _) (by omega) L).trans_lt (r N (le_max_right _ _))

open Lean in
run_cmd do
  for (n,deps) in #[
      (`LadderTail.cutoff, #[`IslandLadder.late, `LadderTail.failure, `LadderTail.tailMass]),
      (`LadderTail.vanishing, #[`LadderTail.cutoff])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end LadderTail
