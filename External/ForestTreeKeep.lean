import ForestTreeTail

namespace ForestTreeKeep
open ForestGateFamily ForestOddTight Finset ForestTreeSum

theorem keep {n : ℕ} {W : Finset ℕ} {f : ℕ→ℕ} (h : 2^128≤n)
    (B : 2^(gate n-181*height n/1000000)<W.card) (I : Set.InjOn f W)
    (H : ∀ q∈W,q<2^gate n ∧ f q<2^gate n) :
    ∃ S⊆W,2^(gate n-182*height n/1000000)<S.card ∧ ∀ q∈S,
      loss W ((gate n+3)/4) q<2000*height n/1000000 ∧
      loss (W.image f) ((gate n+3)/4) (f q)<2000*height n/1000000 := by
  let j := (gate n+3)/4
  let b := 2000*height n/1000000
  let d := gate n-182*height n/1000000
  let X := W.filter fun q => b≤loss W j q
  let Y := W.filter fun q => b≤loss (W.image f) j (f q)
  have A : X.card≤2^d := ForestTreeTail.tail h (fun q Q => (H q Q).1)
  have C : Y.card≤2^d := by
    have im : ∀ y∈W.image f,y<2^gate n := by
      intro y T
      obtain ⟨q,Q,rfl⟩ := mem_image.mp T
      exact (H q Q).2
    apply le_trans _ (ForestTreeTail.tail h im)
    apply card_le_card_of_injOn f
    · intro q Q
      obtain ⟨w,e⟩ := mem_filter.mp Q
      exact mem_filter.mpr ⟨mem_image_of_mem _ w,e⟩
    exact fun _ P _ Q => I (mem_filter.mp P).1 (mem_filter.mp Q).1
  refine ⟨W \ (X ∪ Y),sdiff_subset,?_,?_⟩
  · have size := (scale h).1
    unfold IslandPortRatioFutureScale.E at size
    have p : d+2≤gate n-181*height n/1000000 := by
      unfold d gate IslandPortRatioRelayTop.top
      omega
    have a := (Nat.pow_le_pow_right (by decide : 0<2) p).trans_lt B
    rw [pow_add,show (2:ℕ)^2=4 by decide] at a
    have c := card_union_le X Y
    have l := le_card_sdiff (t:=W) (s:=X∪Y)
    change 2^d < _
    omega
  intro q Q
  obtain ⟨m,e⟩ := mem_sdiff.mp Q
  exact ⟨lt_of_not_ge (fun g => e (mem_union_left _ (mem_filter.mpr ⟨m,g⟩))),
    lt_of_not_ge (fun g => e (mem_union_right _ (mem_filter.mpr ⟨m,g⟩)))⟩

open Lean in
run_cmd do
  let n := `ForestTreeKeep.keep
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Quot.sound,`Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestTreeTail.tail,`ForestOddTight.scale,`Finset.card_le_card_of_injOn] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestTreeKeep
