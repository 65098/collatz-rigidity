import ForestLateBudget
import ForestLateCount

namespace ForestLateWindow
open GuardDualTable GuardDualShift GuardDualFuture ForestGateFamily ForestDualGate
open GateTest Classical Finset Filter ForestLateBudget
open GuardDualLate (Far)
open ForestBucketGrid (Uniform)
open ForestBucketBudget (charge)
variable {n : ℕ} {S : Finset ℕ} {D : ℕ → Data n}

theorem trim (g : Ordered S D) {K R : ℕ} (k : 1≤K) (p : 2^height n≤K*R) (T : ℕ) :
    ∃ U⊆S, Ordered U D ∧ (∀ i∈U, Far K T (D i)) ∧
      S.card≤U.card+(n+1)^2*((2*T+1)*7*(3*R+1)) := by
  let V := fun q : Fin (n+1) × Fin (n+1) => S.filter fun i =>
    (D i).h q.2+9≤(D i).h q.1 ∧ Near K T ((D i).z q.1) ((D i).v q.2)
  have f (q) : (V q).card≤(2*T+1)*7*(3*R+1) := by
    by_cases e : (V q).Nonempty
    · obtain ⟨i,w⟩ := e
      obtain ⟨u,h,_⟩ := mem_filter.mp w
      apply le_trans _ (ForestLateCount.count g u h k p T)
      exact card_le_card (fun m v => mem_filter.mpr ⟨(mem_filter.mp v).1,(mem_filter.mp v).2.2⟩)
    simp [not_nonempty_iff_eq_empty.mp e]
  let U := S \ univ.biUnion V
  have t : U⊆S := sdiff_subset
  refine ⟨U,t,⟨⟨⟨fun i v => g.1.1.1 _ (t v),fun i v j w => g.1.1.2.1 _ (t v) _ (t w),
    fun i v j w => g.1.1.2.2 _ (t v) _ (t w)⟩,fun i v j w => g.1.2 _ (t v) _ (t w)⟩,
    fun i v => g.2.1 _ (t v),fun i v j w => g.2.2 _ (t v) _ (t w)⟩,?_,?_⟩
  · intro i v j l h m
    exact (mem_sdiff.mp v).2 (mem_biUnion.mpr ⟨(j,l),mem_univ _,mem_filter.mpr ⟨t v,h,m⟩⟩)
  have sub : S⊆U∪univ.biUnion V := by
    intro i v
    by_cases e : i∈univ.biUnion V
    · exact mem_union_right _ e
    exact mem_union_left _ (mem_sdiff.mpr ⟨v,e⟩)
  apply ((card_le_card sub).trans (card_union_le ..)).trans
  apply Nat.add_le_add_left
  have z := card_biUnion_le (s:=univ) (t:=V)
  apply z.trans
  have y := sum_le_card_nsmul univ (fun q => (V q).card) _ (fun q _ => f q)
  simpa only [smul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_fin,pow_two] using y

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∃ (S : Finset ℕ) (D : ℕ → GuardDualTable.Data n), Uniform S D ∧
      (∀ i∈S, Far (K n) (T n) (D i)) ∧ 2^bits n < (S.card+1)*2^(charge n+1) := by
  apply ((ForestBucketGrid.forced bad).and_eventually (eventually_ge_atTop (2^128))).mono
  rintro n ⟨⟨S,D,g,h⟩,a⟩
  have p : 2^height n≤K n*R n := by
    rw [K,R,← pow_add,Nat.add_sub_of_le (by omega : 51*height n/100≤height n)]
  obtain ⟨U,t,w,f,e⟩ := ForestLateWindow.trim g.1 (Nat.two_pow_pos _) p (T n)
  refine ⟨U,D,⟨w,fun i l => g.2.1 i (t l),fun i l j m => g.2.2 i (t l) j (t m)⟩,f,?_⟩
  change 2^bits n<(S.card+1)*2^charge n at h
  have v := budget a
  rw [pow_succ 2 (charge n)] at v ⊢
  linarith only [h,v,Nat.mul_le_mul_right (2^charge n) e]

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestLateWindow.trim, #[`ForestLateCount.count, `Finset.card_biUnion_le]),
      (`ForestLateWindow.forced, #[`ForestBucketGrid.forced, `ForestLateWindow.trim, `ForestLateBudget.budget])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestLateWindow
