import GridMoment
namespace B2Grid
open GateTest Finset CrossScale GridAverage GridVisit GridCriterion GridMoment GridSpread GridColumn

theorem qtwo {m J r N : ℕ} (c : checked m)
    (p : 2*(N*W r) ≤ 2*∑ i ∈ range N, samples m J r N i) :
    ∀ i ∈ range N, samples m J r N i = W r := by
  have u : ∀ j, samples m J r N j ≤ W r := fun j =>
    (Nat.le_add_right _ _).trans (cap c J r (N+j))
  intro i l
  by_contra e
  have strict := Finset.sum_lt_sum (s:=range N) (f:=samples m J r N) (g:=fun _ => W r)
    (fun j _ => u j) ⟨i,l,lt_of_le_of_ne (u i) e⟩
  simp only [sum_const,card_range,smul_eq_mul] at strict
  omega

theorem allVisited (g : ∀ x, 0 < x → Converges x) (r N : ℕ) (p : 0<N) :
    ∃ J, ∀ i, samples 2 J r N i = W r ∨ N ≤ i := by
  have e : ∀ L : ℕ, ∃ J, ∀ y < L, 0 < y → visits 2 J y := by
    intro L
    induction L with
    | zero => exact ⟨0,fun _ _ => by omega⟩
    | succ n ih =>
      obtain ⟨J,t⟩ := ih
      by_cases a : 0<n
      · obtain ⟨k,f⟩ := g n a
        refine ⟨J+k,?_⟩
        intro y l b
        by_cases u : y=n
        · subst y
          exact ⟨k,by omega,by omega,by omega⟩
        obtain ⟨z,h,c,d⟩ := t y (by omega) b
        exact ⟨z,by omega,c,d⟩
      exact ⟨J,fun _ _ _ => by omega⟩
  obtain ⟨J,t⟩ := e (W r + W r*(N+N))
  refine ⟨J,fun i => ?_⟩
  by_cases b : N ≤ i
  · exact .inr b
  left
  unfold samples hits
  apply Eq.trans (b:=∑ _ ∈ range (W r), (1:ℕ))
  · apply sum_congr rfl
    intro v l
    apply if_pos
    apply t
    · exact Nat.add_lt_add_of_lt_of_le (mem_range.mp l) (Nat.mul_le_mul_left _ (by omega))
    unfold entry
    positivity
  simp

theorem moment_iff :
    (∀ d L : ℕ, 0<d → ∃ m J q B r N : ℕ, checked m ∧ 0<q ∧
      6152*d*q ≤ B ∧ L ≤ r ∧ L ≤ N ∧ size (B*r) ≤ N ∧
      2*(N*W r) ≤ q*∑ i ∈ range N, samples m J r N i ∧
      d*q^2*spread N (samples m J r N) < (N*W r)^2) ↔
      ∀ x, 0 < x → Converges x := by
  refine ⟨GridMoment.sufficient,?_⟩
  intro g d L _
  let B := 6152*d*2
  let N := L + size (B*L) + 1
  have p : 0<N := by unfold N;omega
  obtain ⟨J,h⟩ := allVisited g L N p
  have h' (i : ℕ) (a : i ∈ range N) := (h i).resolve_right (not_le.mpr (mem_range.mp a))
  refine ⟨2,J,2,B,L,N,(fun y y0 _ => g y y0),by decide,le_rfl,le_rfl,by unfold N;omega,
    by unfold N;omega,?_,?_⟩
  · rw [sum_congr (s₂:=range N) (g:=fun _ => W L) rfl h']
    simp
  have z : spread N (samples 2 J L N) = 0 := by
    apply sum_eq_zero
    intro i a
    apply sum_eq_zero
    intro j b
    simp [squareGap,h' i a,h' j b]
  rw [z,mul_zero]
  unfold W
  positivity
#print axioms qtwo
#print axioms allVisited
#print axioms moment_iff
end B2Grid
