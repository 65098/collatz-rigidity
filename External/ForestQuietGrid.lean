import ForestQuietRank
import ForestQuietRect
namespace ForestQuietGrid
open ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open ForestJointSafe IslandPortRatioPalette IslandPortRatioRelay StripNearTest StripPoolAfter
open GuardDualSlope IslandPortRatioPoolWord Finset Classical GuardLinkJumpExtreme
noncomputable section
variable {n : ℕ}

theorem grid {f : ℕ → Sample n} {E Z W : Finset ℕ} {d : ℕ}
    (a : 2^128≤n) (D : height n/20000≤d) (ne : E.Nonempty)
    (p : ∀ i∈E, real (F f i)) (k : ∀ i∈E,∀ j∈E,key (F f i)=key (F f j))
    (h : Joint f E Z W d) :
    ∃ r : ℕ → ℕ → ℕ, (∀ x∈W, RowsAt f x E (r x) ∧ ∀ i∈E,∀ j b,∀ z,
      (z∈Z ∧ z∈shell n ∨ ∃ l, l ≤ i ∧ z∈lot (f l)) →
      Strong n z (out (atRow (F f i) (r x i)) j b)) ∧
    ∃ C : Finset (Col n), n/2^100<C.card ∧
      ∀ v : Fin 4 ↪ ℕ, (∀ i,v i∈E) →
      ∀ X⊆W,∀ Y⊆W,∀ m : ℕ,0<X.card → 0<Y.card → 32*m≤Y.card →
        ∃ i j : Fin 4, v i≠v j ∧ ∃ A⊆X,∃ B⊆Y,B.card=m ∧ X.card≤16*(A.card*2^(m*5)) ∧
        ∀ x∈A,∀ y∈B,∀ l∈C,∀ b,¬jumps f r x y (v i) (v j) l b := by
  obtain ⟨r,g,C,c,t⟩ := extreme a D ne p k h
  refine ⟨r,g,C,c,?_⟩
  intro v u X s Y z m b e l
  let q : Fin 16 ≃ Fin 4 × Fin 4 := Fintype.equivOfCardEq (by simp)
  let R := fun x y (w : Fin 16) => v (q w).1≠v (q w).2 ∧
    ∀ j∈C,∀ o,¬jumps f r x y (v (q w).1) (v (q w).2) j o
  have cover : ∀ x∈X,∀ y∈Y,∃ w,R x y w := by
    intro x hx y hy
    obtain ⟨i,I,j,_,U,H⟩ := t x (s hx) y (z hy)
    obtain ⟨i,j,ij,L⟩ := ForestQuietRank.quiet p k (g x (s hx)).1 (g y (z hy)).1 I U H v u
    refine ⟨q.symm (i,j),?_⟩
    unfold R
    rw [q.apply_symm_apply]
    exact ⟨v.injective.ne ij,L⟩
  obtain ⟨w,A,sub,B,subB,size,vol,H⟩ := ForestQuietRect.rect X Y R cover b e l
  have pos : 0<A.card := by
    by_contra! f0
    rw [Nat.eq_zero_of_le_zero f0,zero_mul,mul_zero] at vol
    omega
  by_cases hm : m=0
  · exact ⟨0,1,v.injective.ne (by decide),A,sub,B,subB,size,vol,by
      rw [card_eq_zero.mp (size.trans hm)]
      simp⟩
  obtain ⟨x,hx⟩ := card_pos.mp pos
  obtain ⟨y,hy⟩ := card_pos.mp (show 0<B.card by omega)
  exact ⟨(q w).1,(q w).2,(H x hx y hy).1,A,sub,B,subB,size,vol,fun x a y b => (H x a y b).2⟩
end
open Lean in
run_cmd do
  let n := `ForestQuietGrid.grid
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`GuardLinkJumpExtreme.extreme, `ForestQuietRank.quiet, `ForestQuietRect.rect, `Fintype.equivOfCardEq] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestQuietGrid
