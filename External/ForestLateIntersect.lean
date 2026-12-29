import ForestLateWindow

namespace ForestLateIntersect
open GuardDualTable Finset ForestBucketGrid
variable {n : ℕ} {S : Finset ℕ} {D : ℕ → Data n}

theorem restrict (g : Uniform S D) {U : Finset ℕ} (s : U⊆S) : Uniform U D := by
  have t := g.1
  exact ⟨⟨⟨⟨fun i v => t.1.1.1 i (s v),fun i v j w => t.1.1.2.1 i (s v) j (s w),
    fun i v j w => t.1.1.2.2 i (s v) j (s w)⟩,fun i v j w => t.1.2 i (s v) j (s w)⟩,
    fun i v => t.2.1 i (s v),fun i v j w => t.2.2 i (s v) j (s w)⟩,
    fun i v => g.2.1 i (s v),fun i v j w => g.2.2 i (s v) j (s w)⟩

theorem trim (g : Uniform S D) (m C : ℕ) (P : ℕ → Data n → Prop)
    (h : ∀ t≤m, ∃ U⊆S, (∀ i∈U,P t (D i)) ∧ S.card≤U.card+C) :
    ∃ U⊆S, Uniform U D ∧ (∀ i∈U,∀ t≤m,P t (D i)) ∧ S.card≤U.card+(m+1)*C := by
  induction m with
  | zero =>
    obtain ⟨U,s,p,b⟩ := h 0 le_rfl
    exact ⟨U,s,restrict g s,fun i v t l => Nat.eq_zero_of_le_zero l ▸ p i v,by simpa using b⟩
  | succ m ih =>
    obtain ⟨U,s,_,p,b⟩ := ih (fun t l => h t (by omega))
    obtain ⟨V,r,q,c⟩ := h (m+1) le_rfl
    have e : U∩V ⊆ S := inter_subset_left.trans s
    refine ⟨U∩V,e,restrict g e,?_,?_⟩
    · intro i v t l
      obtain ⟨u,w⟩ := mem_inter.mp v
      rcases Nat.eq_or_lt_of_le l with rfl|a
      · exact q i w
      exact p i u t (by omega)
    have a := card_union_add_card_inter U V
    have f := card_le_card (union_subset s r)
    rw [Nat.succ_mul (m+1)]
    omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestLateIntersect.restrict, #[`ForestBucketGrid.Uniform]),
      (`ForestLateIntersect.trim, #[`ForestLateIntersect.restrict,
        `Finset.card_union_add_card_inter,`Finset.union_subset])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestLateIntersect
