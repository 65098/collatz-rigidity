import ForestOddLinear

namespace ForestOddCut
open ForestGateFamily FloorVisits Clock24 CrossScale Finset IslandPortRatioRelayDrop

theorem cut {n t q z : ℕ} {S : Finset ℕ} (T : t≤5*height n)
    (L : ∀ x∈S,Landing (2^(stop n)) x z t ∧ odds x t=q) (a : ℕ) (l : stop n≤a) :
    ∃ V⊆S,S.card≤V.card*(5*height n+1)^2 ∧ ∃ u≤t,∃ p,∀ x∈V,
      Landing (2^a) x (run x u) u ∧ odds x u=p ∧
      Landing (2^(stop n)) (run x u) z (t-u) ∧ odds (run x u) (t-u)=q-p := by
  classical
  have first (x) (X : x∈S) : ∃ u≤t,Landing (2^a) x (run x u) u := by
    have endAt : run x t≤2^a :=
      (L x X).1.1.le.trans ((L x X).1.2.1.trans (Nat.pow_le_pow_right (by decide) l))
    have e : ∃ u,run x u≤2^a := ⟨t,endAt⟩
    exact ⟨Nat.find e,Nat.find_min' e endAt,rfl,Nat.find_spec e,
      fun _ I => lt_of_not_ge (Nat.find_min e I)⟩
  choose! f g h using first
  let W := range (t+1) ×ˢ range (t+1)
  let F := fun x => (f x,odds x (f x))
  let B := fun p => S.filter fun x => F x=p
  have sub : S⊆W.biUnion B := by
    intro x X
    have b := (ForestGateFiber.oddCount x (f x)).trans (g x X)
    exact mem_biUnion.mpr ⟨F x,mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (g x X)),
      mem_range.mpr (Nat.lt_succ_of_le b)⟩,mem_filter.mpr ⟨X,rfl⟩⟩
  have w : W.Nonempty := ⟨(0,0),by simp [W]⟩
  obtain ⟨⟨u,p⟩,I,m⟩ := exists_max_image W (fun j => (B j).card) w
  refine ⟨B (u,p),filter_subset ..,?_,u,Nat.le_of_lt_succ (mem_range.mp (mem_product.mp I).1),p,?_⟩
  · apply (card_le_card sub).trans
    apply card_biUnion_le.trans
    apply (sum_le_card_nsmul _ _ _ m).trans
    rw [smul_eq_mul,mul_comm]
    apply Nat.mul_le_mul_left
    simpa [W,pow_two] using Nat.pow_le_pow_left (Nat.succ_le_succ T) 2
  intro x X
  obtain ⟨J,e⟩ := mem_filter.mp X
  obtain ⟨A,C⟩ := Prod.mk.inj e
  have R := h x J
  rw [A] at R C
  obtain ⟨_,v,b⟩ := ForestTernaryStep.segment l (L x J).1 R
  rw [(L x J).2,C] at b
  exact ⟨R,C,v,b⟩

open Lean in
run_cmd do
  let n := `ForestOddCut.cut
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestTernaryStep.segment,`ForestGateFiber.oddCount,
      `Finset.exists_max_image,`Finset.card_biUnion_le] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestOddCut
