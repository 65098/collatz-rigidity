import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace ForestDualSelect3
open Finset

theorem select (n R : ℕ) (dest : ℕ → ℕ) (A : Finset ℕ → Finset ℕ → Finset ℕ → Prop)
    (h : ∀ Z F W : Finset ℕ, Z.card≤R*(n+1) → F.card≤R*(n+1) → W.card≤R*(n+1) →
      ∃ T E V : Finset ℕ, T.card=n+1 ∧ E.card=n+1 ∧ V.card≤n+1 ∧
        Disjoint (T.image dest) Z ∧ Disjoint E F ∧ Disjoint V W ∧ A T E V) :
    ∃ f g k : ℕ → Finset ℕ, (∀ i<R, (f i).card=n+1 ∧ (g i).card=n+1 ∧
      (k i).card≤n+1 ∧ A (f i) (g i) (k i)) ∧
      ∀ i<R, ∀ j<R, i≠j → Disjoint ((f i).image dest) ((f j).image dest) ∧
        Disjoint (g i) (g j) ∧ Disjoint (k i) (k j) := by
  induction R with
  | zero => exact ⟨fun _ => ∅,fun _ => ∅,fun _ => ∅,by simp⟩
  | succ R ih =>
    have v := Nat.mul_le_mul_right (n+1) (Nat.le_succ R)
    obtain ⟨T,E,V,t,d⟩ := ih (fun Z F W a b c => h Z F W (a.trans v) (b.trans v) (c.trans v))
    have cap (U : ℕ → Finset ℕ) (u : ∀ i<R, (U i).card≤n+1) :
        ((range R).biUnion U).card ≤ (R+1)*(n+1) := by
      apply card_biUnion_le.trans
      apply (sum_le_card_nsmul _ _ (n+1) (fun i m => u i (mem_range.mp m))).trans
      simpa using v
    obtain ⟨X,Y,B,x,y,w,p,q,r,a⟩ := h _ _ _ (cap (fun i => (T i).image dest)
      (fun i m => card_image_le.trans (t i m).1.le)) (cap E (fun i m => (t i m).2.1.le))
      (cap V (fun i m => (t i m).2.2.1))
    have z (i : ℕ) (m : i<R) : Disjoint (X.image dest) ((T i).image dest) ∧ Disjoint Y (E i) ∧ Disjoint B (V i) :=
      ⟨p.mono_right (fun _ u => mem_biUnion.mpr ⟨i,mem_range.mpr m,u⟩),
       q.mono_right (fun _ u => mem_biUnion.mpr ⟨i,mem_range.mpr m,u⟩),
       r.mono_right (fun _ u => mem_biUnion.mpr ⟨i,mem_range.mpr m,u⟩)⟩
    refine ⟨fun i => if i=R then X else T i,fun i => if i=R then Y else E i,
      fun i => if i=R then B else V i,?_,?_⟩
    · intro i m
      dsimp only
      split
      · exact ⟨x,y,w,a⟩
      exact t i (by omega)
    intro i m j l b
    dsimp only
    split <;> split
    · omega
    · exact z j (by omega)
    · exact ⟨(z i (by omega)).1.symm,(z i (by omega)).2.1.symm,(z i (by omega)).2.2.symm⟩
    exact d i (by omega) j (by omega) b

open Lean in
run_cmd do
  let n := `ForestDualSelect3.select
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`Finset.card_biUnion_le, `Finset.card_image_le] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end ForestDualSelect3
