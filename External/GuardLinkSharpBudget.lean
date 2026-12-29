-- Lean 4.30.0-rc2. One common accounting inequality even for overlapping, weighted menus.
import GuardLinkSharpCount
namespace GuardLinkSharpBudget
open GuardLinkSharpSelect GuardLinkSharpGroups GuardLinkSharpCount
open ForestGateFamily GuardDualTable GuardDualSlope IslandPortRatioFutureCode
open Finset Classical IslandPortRatioDirectPack IslandPortRatioGroupLayer IslandPortRatioGroupTrim
open CrossScale Clock24 IslandPortRatioFutureAvoid Filter GateTest IslandPortRatioGroupJoint
open GuardLinkSharpBall
noncomputable section
variable {n : ℕ} {D : ℕ → Data n} {V R : Finset ℕ} {F : ℕ → Key n}

def Use (D : ℕ → Data n) (i y : ℕ) (P : ℕ → ℕ) (late : Bool) :=
  ∃ l b,∃ t≤height n,run (out (D i) l b) t=y ∧
    (if late then 2*(miss n (out (D i) l b) P).card≤GuardLinkSharpBall.gap n else t≤start n)

theorem single (p : RowSet D R) {i j : ℕ} (I : i∈R) (J : j∈R)
    {y : ℕ} {P : ℕ → ℕ} {mode : Bool} (u : Use D i y P mode) (v : Use D j y P mode) : i=j := by
  by_contra e
  obtain ⟨l,b,t,T,g,a⟩ := u
  obtain ⟨k,c,w,W,h,d⟩ := v
  obtain ⟨s,f⟩ := p i I j J e l b k c t T w W (g.trans h.symm)
  have := triangle n (out (D i) l b) (out (D j) k c) P
  cases mode <;> simp only [Bool.false_eq_true,if_false,if_true] at a d <;> omega

theorem weighted (p : RowSet D R) {α : Type} (A : Finset α)
    (Z : α → ℕ) (P : α → ℕ → ℕ) (m : α → Bool) (w : ℕ → α → ℝ)
    (h : ∀ i∈R,∀ y∈A,w i y≤1 ∧ (0<w i y → Use D i (Z y) (P y) (m y))) :
    (∑ i∈R,∑ y∈A,w i y) ≤ A.card := by
  rw [sum_comm]
  apply le_trans (b:=∑ _y∈A,(1:ℝ)) _ (by simp)
  apply sum_le_sum
  intro y Y
  by_cases e : ∃ i∈R,0<w i y
  · obtain ⟨i,I,t⟩ := e
    rw [←add_sum_erase _ _ I]
    have q : ∑ j∈R.erase i,w j y≤0 := by
      apply sum_nonpos
      intro j J
      obtain ⟨ne,u⟩ := mem_erase.mp J
      exact le_of_not_gt (fun v => ne (single p u I ((h j u y Y).2 v) ((h i I y Y).2 t)))
    exact (add_le_of_nonpos_right q).trans (h i I y Y).1
  push Not at e
  exact (sum_nonpos e).trans zero_le_one

theorem bound (p : RowSet D R) (a : lower n<R.card) {α : Type} (A : Finset α)
    (Z : α → ℕ) (P : α → ℕ → ℕ) (m : α → Bool) (w : ℕ → α → ℝ)
    (h : ∀ i∈R,∀ y∈A,w i y≤1 ∧ (0<w i y → Use D i (Z y) (P y) (m y)))
    (u : ∀ i∈R,1≤∑ y∈A,w i y) : lower n<A.card := by
  apply a.trans_le
  have v := (sum_le_sum u).trans (weighted p A Z P m w h)
  simpa using v

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,∃ D : ℕ → Data n,Pool D ∧ ∃ V F G,Structure D V F G ∧ TogetherAt D V F ∧
      Batch D V F ∧ ∃ R⊆V,lower n<R.card ∧ RowSet D R := by
  apply (GuardLinkSharpGroups.forced bad).mono
  rintro n ⟨D,p,V,F,G,h,t,b⟩
  exact ⟨D,p,V,F,G,h,t,b,combine b⟩
#print axioms bound
#print axioms forced
end
end GuardLinkSharpBudget
