import ForestBandResult

namespace ForestSlotSelect
open ForestGateFamily Clock24 CrossScale Finset ForestOddTight IslandPortRatioFutureScale

theorem select {n u : ℕ} {S : Finset ℕ} (h : 2^128≤n) (U : u≤5*height n)
    (B : 2^(gate n-88*height n/1000000)<S.card) (x y : ℕ→ℕ)
    (F : ∀ b∈S,∃ t<u,run (x b) t=run (y b) t ∧ ∀ d<t,run (x b) d≠run (y b) d) :
    ∃ C⊆S,2^(gate n-89*height n/1000000)<C.card ∧ ∃ t<u,∃ m,∀ b∈C,
      run (x b) t=run (y b) t ∧ (∀ d<t,run (x b) d≠run (y b) d) ∧
      odds (run (x b) t) (u-t)=m := by
  classical
  choose! f l g using F
  let W := range u ×ˢ range (u+1)
  let key := fun b => (f b,odds (run (x b) (f b)) (u-f b))
  let A := fun p => S.filter fun b => key b=p
  have sub : S⊆W.biUnion A := by
    intro b I
    have r := ForestGateFiber.oddCount (run (x b) (f b)) (u-f b)
    exact mem_biUnion.mpr ⟨key b,mem_product.mpr ⟨mem_range.mpr (l b I),
      mem_range.mpr (r.trans_lt (Nat.lt_succ_of_le (Nat.sub_le ..)))⟩,mem_filter.mpr ⟨I,rfl⟩⟩
  obtain ⟨b,I⟩ := card_pos.mp ((Nat.two_pow_pos _).trans B)
  have w : W.Nonempty := ⟨(f b,0),mem_product.mpr ⟨mem_range.mpr (l b I),by simp⟩⟩
  obtain ⟨⟨t,m⟩,J,M⟩ := exists_max_image W (fun j => (A j).card) w
  refine ⟨A (t,m),filter_subset ..,?_,t,mem_range.mp (mem_product.mp J).1,m,?_⟩
  · obtain ⟨size,room,_⟩ := scale h
    have ep : 8≤E n := by unfold E; omega
    have v : W.card≤2^E n*2^E n := by
      rw [show W = range u ×ˢ range (u+1) from rfl,card_product,card_range,card_range]
      exact Nat.mul_le_mul (by omega) (by omega)
    by_contra! p
    apply B.not_ge
    apply (card_le_card sub).trans
    apply card_biUnion_le.trans
    apply (sum_le_card_nsmul _ _ _ M).trans
    rw [smul_eq_mul]
    apply (Nat.mul_le_mul v p).trans
    rw [←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold gate IslandPortRatioRelayTop.top;omega)
  intro v V
  obtain ⟨a,e⟩ := mem_filter.mp V
  obtain ⟨T,r⟩ := Prod.mk.inj e
  have p := g v a
  rw [T] at p r
  exact ⟨p.1,p.2,r⟩

open Lean in
run_cmd do
  let n := `ForestSlotSelect.select
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Quot.sound,`Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestOddTight.scale,`ForestGateFiber.oddCount,`Finset.exists_max_image,
      `Finset.card_biUnion_le] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestSlotSelect
