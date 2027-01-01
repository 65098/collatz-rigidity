import StripLandingWindow
namespace RightCollision
open StripLandingCell StripLandingWindow StripBillRange Finset Classical
noncomputable section
def M (J : Finset ℕ) (S : ℕ → Finset ℕ) := ∑ j∈J, ∑ x∈S j, (x:ℝ)⁻¹
def atZ (L A K z : ℕ) (S : ℕ → Finset ℕ) (j : ℕ) :=
  (S j).filter (fixed L A K z)
theorem unique {L A K x z y : ℕ} (a : fixed L A K z x) (b : fixed L A K y x) : z=y := by
  obtain ⟨i,_,_,u,_⟩ := a
  obtain ⟨j,_,_,v,_⟩ := b
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((v.2.2 i h).not_ge (u.1 ▸ u.2.1))
  · subst j;exact u.1.symm.trans v.1
  · exact False.elim ((u.2.2 j h).not_ge (v.1 ▸ v.2.1))

theorem partialMass (J B : Finset ℕ) (S : ℕ → Finset ℕ) (L A K : ℕ) :
    ∑ z∈B, M J (atZ L A K z S) ≤ M J S := by
  unfold M atZ
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  by_cases c : ∃ z∈B, fixed L A K z x
  · obtain ⟨z,a,b⟩ := c
    rw [sum_eq_single_of_mem z a,if_pos b]
    intro y _ v
    exact if_neg (fun w => v (unique w b))
  simp only [not_exists,not_and] at c
  rw [sum_eq_zero (fun z e => if_neg (c z e))]
  positivity

theorem collision : ∃ C : ℝ, 0≤C ∧ ∀ {w L H r A K : ℕ} {S : ℕ → Finset ℕ},
    StripLandingCell.floor w≤L → 1≤w → 1≤H → inside S r H →
    ∀ J B : Finset ℕ, (∀ j∈J, H^2+w≤j+1) →
    (H:ℝ)*2^w*(∑ z∈B, M J (atZ L A K z S)^2) ≤ C*J.card*M J S := by
  obtain ⟨C,c,a⟩ := StripLandingWindow.bound
  refine ⟨C,c,?_⟩
  intro w L H r A K S l p h u J B g
  apply le_trans _ (mul_le_mul_of_nonneg_left (partialMass J B S L A K) (by positivity : 0≤C*J.card))
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro z _
  rw [pow_two,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by unfold M; positivity)
  have d : inside (atZ L A K z S) r H :=
    ⟨fun j => (filter_subset _ _).trans (u.1 j),fun j x v => u.2 j x (mem_filter.mp v).1⟩
  have e := a (A:=A) (K:=K) (Z:=fun _ => {z}) l p h d J
    (fun j m => ⟨g j m,fun _ v => ⟨z,mem_singleton_self _,(mem_filter.mp v).2⟩⟩)
  simpa only [card_singleton,Nat.cast_one,sum_const,nsmul_eq_mul,mul_one] using e
#print axioms unique
#print axioms partialMass
#print axioms collision
end
end RightCollision
