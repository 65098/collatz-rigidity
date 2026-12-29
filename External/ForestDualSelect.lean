import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace ForestDualSelect
open Finset

theorem select (n R : ℕ) (dest : ℕ → ℕ) (A : Finset ℕ → Finset ℕ → Prop)
    (h : ∀ Z F : Finset ℕ, Z.card≤R*(n+1) → F.card≤R*(n+1) →
      ∃ T E : Finset ℕ, T.card=n+1 ∧ E.card=n+1 ∧ Disjoint (T.image dest) Z ∧
        Disjoint E F ∧ A T E) :
    ∃ T E : ℕ → Finset ℕ, (∀ i<R, (T i).card=n+1 ∧ (E i).card=n+1 ∧ A (T i) (E i)) ∧
      ∀ i<R, ∀ j<R, i≠j → Disjoint ((T i).image dest) ((T j).image dest) ∧ Disjoint (E i) (E j) := by
  induction R with
  | zero => exact ⟨fun _ => ∅,fun _ => ∅,by simp⟩
  | succ R ih =>
    have v := Nat.mul_le_mul_right (n+1) (Nat.le_succ R)
    obtain ⟨T,E,t,d⟩ := ih (fun Z F a b => h Z F (a.trans v) (b.trans v))
    have cap (U : ℕ → Finset ℕ) (u : ∀ i<R, (U i).card≤n+1) :
        ((range R).biUnion U).card ≤ (R+1)*(n+1) := by
      apply card_biUnion_le.trans
      apply (sum_le_card_nsmul _ _ (n+1) (fun i m => u i (mem_range.mp m))).trans
      simpa using v
    obtain ⟨X,Y,x,y,p,q,a⟩ := h _ _ (cap (fun i => (T i).image dest)
      (fun i m => card_image_le.trans (t i m).1.le)) (cap E (fun i m => (t i m).2.1.le))
    have z (i : ℕ) (m : i<R) : Disjoint (X.image dest) ((T i).image dest) ∧ Disjoint Y (E i) :=
      ⟨p.mono_right (fun _ u => mem_biUnion.mpr ⟨i,mem_range.mpr m,u⟩),
       q.mono_right (fun _ u => mem_biUnion.mpr ⟨i,mem_range.mpr m,u⟩)⟩
    refine ⟨fun i => if i=R then X else T i,fun i => if i=R then Y else E i,?_,?_⟩
    · intro i m
      dsimp only
      split
      · exact ⟨x,y,a⟩
      exact t i (by omega)
    intro i m j l b
    dsimp only
    split <;> split
    · omega
    · exact z j (by omega)
    · exact ⟨(z i (by omega)).1.symm,(z i (by omega)).2.symm⟩
    exact d i (by omega) j (by omega) b

open Lean in
run_cmd do
  let n := `ForestDualSelect.select
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`Finset.card_biUnion_le, `Finset.card_image_le] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end ForestDualSelect
