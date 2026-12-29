import IslandJoint

namespace IslandDiagonal
open Filter GateTest IslandEscape GuardRunStack

/-- The selected entries inject into the disjoint union of summable row tails. -/
theorem select (f : ℕ → ℕ → ℝ) (nn : ∀ k m, 0 ≤ f k m)
    (s : ∀ k, Summable (f k)) :
    ∃ R : ℕ → ℕ, Tendsto R atTop atTop ∧ Summable (fun m => f (R m) m) := by
  have tails (k : ℕ) : ∃ n : ℕ, ∑' i : ℕ, f k (i+n) < (1/2:ℝ)^k :=
    ((tendsto_sum_nat_add (f k)).eventually (gt_mem_nhds (by positivity))).exists
  choose N cap using tails
  let g : ℕ × ℕ → ℝ := fun p => f p.1 (p.2 + N p.1)
  have rows (k : ℕ) : Summable (fun i => g (k,i)) :=
    (summable_nat_add_iff (N k)).mpr (s k)
  have sg : Summable g := by
    apply (summable_prod_of_nonneg (fun p => nn _ _)).mpr
    refine ⟨rows, ?_⟩
    exact Summable.of_nonneg_of_le (fun k => tsum_nonneg (fun i => nn _ _))
      (fun k => (cap k).le) (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  let R := fun m : ℕ => Nat.findGreatest (fun k => N k ≤ m) m
  have start (m : ℕ) : N (R (m + N 0)) ≤ m + N 0 :=
    Nat.findGreatest_spec (P:=fun k => N k ≤ m + N 0) (Nat.zero_le _) (Nat.le_add_left _ _)
  refine ⟨R,tendsto_atTop.mpr ?_,(summable_nat_add_iff (N 0)).mp ?_⟩
  · intro k
    exact eventually_atTop.2 ⟨max k (N k),fun m hm =>
      Nat.le_findGreatest (P:=fun i => N i ≤ m) (le_max_left _ _ |>.trans hm)
        (le_max_right _ _ |>.trans hm)⟩
  let ix : ℕ → ℕ × ℕ := fun m => (R (m+N 0), m+N 0-N (R (m+N 0)))
  have recover (m : ℕ) : (ix m).2 + N (ix m).1 = m + N 0 := Nat.sub_add_cancel (start m)
  have inj : Function.Injective ix := by
    intro i j eq
    apply Nat.add_right_cancel (m:=N 0)
    rw [← recover, ← recover, eq]
  apply (sg.comp_injective inj).congr
  intro i
  change f (ix i).1 ((ix i).2 + N (ix i).1) = _
  rw [recover]

theorem diagonal (s : ∀ K : ℕ, Summable (activeRate (fun _ => K))) :
    ∃ R : ℕ → ℕ, Tendsto R atTop atTop ∧ Summable (activeRate R) :=
  select (fun K => activeRate (fun _ => K)) (fun _ _ => by unfold activeRate; positivity) s

theorem wide (bad : ∃ x, 0 < x ∧ ¬Converges x)
    (s : ∀ K : ℕ, Summable (activeRate (fun _ => K))) :
    ∃ R : ℕ → ℕ, Tendsto R atTop atTop ∧ Summable (activeRate R) ∧
      ∀ (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ), (∀ h, M h ≤ 2^(h/4)) →
        ¬Summable (rate (fun h t => IslandJoint.joint M Z h t ∧ IslandGap.Wide (R h) h t)) := by
  obtain ⟨R,t,u⟩ := diagonal s
  exact ⟨R,t,u,fun M Z room => IslandJoint.wide bad M Z room R u⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`IslandDiagonal.select, #[`summable_prod_of_nonneg]),
      (`IslandDiagonal.diagonal, #[`IslandDiagonal.select]),
      (`IslandDiagonal.wide, #[`IslandDiagonal.diagonal, `IslandJoint.wide])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end IslandDiagonal
