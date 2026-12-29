import GuardLinkJumpBatch

namespace ForestJumpBins
open IslandPortRatioRelay ForestGateFamily Finset

private theorem pick {α β : Type} [DecidableEq α] [DecidableEq β]
    [Fintype β] (V : Finset α) (tag : α → β)
    {m : ℕ} (q : Fintype.card β*m<V.card) :
    ∃ u∈(univ : Finset β), m < (V.filter fun j => tag j=u).card := by
  let U := (univ : Finset β)
  rw [←card_univ] at q
  by_contra! z
  apply q.not_ge
  calc
    V.card ≤ (U.biUnion fun u => V.filter fun j => tag j=u).card :=
      card_le_card fun j t => mem_biUnion.mpr ⟨tag j,mem_univ _,mem_filter.mpr ⟨t,rfl⟩⟩
    _ ≤ _ := card_biUnion_le.trans (by rw [←smul_eq_mul,←sum_const];exact sum_le_sum z)

theorem bins {n : ℕ} (a : 2^128≤n) (f : Col n → Fin 4 → ℕ)
    (h : ∀ j b, f j b≤6*(n+2)^6) :
    ∃ W : Finset (Col n), n/2^100<W.card ∧
      ∀ i∈W,∀ j∈W,∀ b, f i b≤f j b+height n/20000/3 := by
  classical
  let B := height n/20000/3+1
  have p : 0<B := Nat.succ_pos _
  have e : (n+2)^6 ≤ 2*(n+1)^6 := by
    have z : 100≤n := by omega
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le z
    ring_nf
    omega
  have l (j b) : f j b/B < 2^25 := by
    apply (Nat.div_lt_iff_lt_mul p).mpr
    have := h j b
    unfold B height
    omega
  let tag := fun j b => (⟨f j b/B,l j b⟩ : Fin (2^25))
  let U := (univ : Finset (Fin 4 → Fin (2^25)))
  let V := (univ : Finset (Col n))
  have c : U.card = 2^100 := by
    simp only [U,card_univ,Fintype.card_fun,Fintype.card_fin]
    rfl
  have q : U.card*(n/2^100)<V.card := by
    rw [c,show V.card=n+1 by simp [V,Col]]
    exact Nat.lt_succ_of_le (Nat.mul_div_le _ _)
  rw [show U.card = Fintype.card (Fin 4 → Fin (2^25)) from card_univ] at q
  have g := pick V tag q
  obtain ⟨u,_,m⟩ := g
  refine ⟨_,m,?_⟩
  intro i x j y b
  have eq : f i b/B=f j b/B :=
    congrArg Fin.val (congrFun ((mem_filter.mp x).2.trans (mem_filter.mp y).2.symm) b)
  have t := Nat.mod_add_div (f i b) B
  rw [eq] at t
  have r := Nat.mod_lt (f i b) p
  have s := Nat.mul_div_le (f j b) B
  change f i b≤f j b+(B-1)
  omega

open Lean in
run_cmd do
  let n := `ForestJumpBins.bins
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`Fintype.card_fun, ``pick, `Nat.mod_add_div] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestJumpBins
