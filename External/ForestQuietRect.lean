import ForestCommonMany
namespace ForestQuietRect
open Finset

private theorem cover (S : Finset ℕ) (U : Fin 16 → Finset ℕ)
    (h : ∀ x∈S,∃ i,x∈U i) : ∃ i,S.card≤16*(U i).card := by
  obtain ⟨i,_,k⟩ := exists_max_image univ (fun i => (U i).card) univ_nonempty
  refine ⟨i,?_⟩
  calc
    _ ≤ (univ.biUnion U).card := card_le_card (by
      intro x hx
      obtain ⟨j,e⟩ := h x hx
      exact mem_biUnion.mpr ⟨j,mem_univ _,e⟩)
    _ ≤ _ := card_biUnion_le.trans ((sum_le_sum k).trans (by simp))

theorem rect (X Y : Finset ℕ) (R : ℕ → ℕ → Fin 16 → Prop)
    (h : ∀ x∈X,∀ y∈Y,∃ i,R x y i) {m : ℕ} (a : 0<X.card) (b : 0<Y.card)
    (c : 32*m≤Y.card) :
    ∃ i,∃ A⊆X,∃ B⊆Y,B.card=m ∧ X.card≤16*(A.card*2^(m*5)) ∧ ∀ x∈A,∀ y∈B,R x y i := by
  classical
  let T (x : ℕ) (i : Fin 16) := Y.filter fun y => R x y i
  let V (i : Fin 16) := X.filter fun x => Y.card≤16*(T x i).card
  obtain ⟨i,e⟩ := cover X V (by
    intro x hx
    obtain ⟨j,l⟩ := cover Y (T x) (by
      intro y hy
      obtain ⟨j,g⟩ := h x hx y hy
      exact ⟨j,mem_filter.mpr ⟨hy,g⟩⟩)
    exact ⟨j,mem_filter.mpr ⟨hx,l⟩⟩)
  obtain ⟨B,s,k,A,u,w,t⟩ := ForestCommonMany.many (V i) Y (fun x => T x i)
    ((Y.card+15)/16) 4 m (by omega) (by omega) (by omega) (by omega) (by
      intro x hx
      have l : Y.card≤16*(T x i).card := (mem_filter.mp hx).2
      exact ⟨filter_subset _ _,by dsimp only;omega⟩)
  exact ⟨i,A,u.trans (filter_subset _ _),B,s,k,e.trans (Nat.mul_le_mul_left 16 w),
    fun x hx y hy => (mem_filter.mp (t x hx hy)).2⟩

open Lean in
run_cmd do
  let n := `ForestQuietRect.rect
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Classical.choice,`Quot.sound].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[``cover,`ForestCommonMany.many] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestQuietRect
