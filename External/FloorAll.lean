import FloorNull

/-! Lift shell bounds from odd 3-adic units to all positive starts. -/
namespace FloorAll
open Finset Filter Topology FloorRestart Q3ShellCount CrossScale
noncomputable section
variable {b h k : ℕ} {A E : Finset ℕ}

theorem shift (b j : ℕ) : run b (j+1) = run (T b) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [run.eq_2,ih,run.eq_2]

theorem triple (a : 2^k ≤ b) (o : b%2=1) :
    T (T (T (4*b+1))) = T b ∧ 2^k ≤ 4*b+1 ∧ 2^k ≤ T (4*b+1) ∧
      2^k ≤ T (T (4*b+1)) := by
  have d : T (4*b+1)=6*b+2 := by unfold T; split <;> omega
  have e : T (6*b+2)=3*b+1 := by unfold T; split <;> omega
  rw [d,e]
  unfold T
  split_ifs <;> omega

theorem lift {P Q : ℕ → ℕ → Prop} {c : ℝ} (r : 0<k)
    (low : ∀ h < k, ∀ A : Finset ℕ, (∀ b ∈ A, b ∈ box h ∧ P h b) →
      (A.card:ℝ) ≤ 10*c*2^h)
    (unit : ∀ h ≥ k, ∀ A : Finset ℕ, (∀ b ∈ A, b ∈ box h ∧ b%2=1 ∧ b%3≠0 ∧ Q h b) →
      (A.card:ℝ) ≤ c*2^h)
    (even : ∀ h ≥ k, ∀ b, b ∈ box h → b%2=0 → P h b → P (h-1) (b/2))
    (same : ∀ h ≥ k, ∀ b, b ∈ box h → P h b → Q h b)
    (move : ∀ h ≥ k, ∀ b, b ∈ box h → b%2=1 → P h b → Q (h+2) (4*b+1))
    (h : ℕ) (A : Finset ℕ) (m : ∀ b ∈ A, b ∈ box h ∧ P h b) :
    (A.card:ℝ) ≤ 10*c*2^h := by
  induction h generalizing A with
  | zero => exact low _ r A m
  | succ h ih =>
    by_cases l : h+1 < k
    · exact low _ l A m
    have d := le_of_not_gt l
    let B := A.filter fun b => b%2=0
    let D := A.filter fun b => ¬ b%2=0
    let U := D.filter fun b => b%3≠0
    let V := D.filter fun b => ¬ b%3≠0
    have s : (B.card:ℝ) ≤ 10*c*2^h := by
      let f := fun b : ℕ => b/2
      have inj : Set.InjOn f B := by
        intro b hb t ht e
        have := (mem_filter.mp (show b ∈ B from hb)).2
        have := (mem_filter.mp (show t ∈ B from ht)).2
        unfold f at e
        omega
      rw [←card_image_iff.mpr inj]
      apply ih
      intro y hy
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      obtain ⟨a,o⟩ := mem_filter.mp hb
      obtain ⟨w,q⟩ := m b a
      refine ⟨?_,even _ d b w o q⟩
      obtain ⟨j,t⟩ := mem_Ico.mp w
      rw [pow_succ] at j t
      unfold f
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    have u : (U.card:ℝ) ≤ c*2^(h+1) := by
      apply unit _ d
      intro b hb
      obtain ⟨t,v⟩ := mem_filter.mp hb
      obtain ⟨a,o⟩ := mem_filter.mp t
      obtain ⟨w,q⟩ := m b a
      exact ⟨w,by omega,v,same _ d b w q⟩
    have v : (V.card:ℝ) ≤ c*2^(h+1+2) := by
      have inj : Set.InjOn (fun b : ℕ => 4*b+1) V := by
        intro b _ t _ e
        dsimp at e
        omega
      rw [←card_image_iff.mpr inj]
      apply unit _ (by omega)
      intro y hy
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      obtain ⟨t,v⟩ := mem_filter.mp hb
      obtain ⟨a,o⟩ := mem_filter.mp t
      obtain ⟨w,q⟩ := m b a
      refine ⟨?_,by omega,by omega,move _ d b w (by omega) q⟩
      obtain ⟨j,l⟩ := mem_Ico.mp w
      unfold box
      rw [pow_succ 2 (h+1+2),pow_add 2 (h+1) 2]
      rw [pow_succ 2 (h+1)] at l
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    have e : B.card + (U.card + V.card) = A.card :=
      (congrArg (B.card + ·) (card_filter_add_card_filter_not (s:=D) (fun b => b%3≠0))).trans
        (card_filter_add_card_filter_not (s:=A) (fun b => b%2=0))
    rw [←e,Nat.cast_add,Nat.cast_add]
    apply le_trans (add_le_add s (add_le_add u v))
    rw [pow_add 2 (h+1) 2,pow_succ]
    exact le_of_eq (by ring)

#print axioms lift
end
end FloorAll
