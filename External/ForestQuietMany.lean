import ForestQuietOrder

namespace ForestQuietMany
open Finset

theorem many {ι : Type} (S : Finset ι) (X Y : Finset ℕ) (f : ι → ℕ → ℕ) :
    ∃ A⊆X,∃ B⊆Y,X.card≤2^S.card*A.card ∧ Y.card≤2^S.card*B.card ∧
      ∀ i∈S,∀ x∈A,∀ y∈B,∀ u∈A,∀ v∈B,(f i x<f i y ↔ f i u<f i v) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨X,Subset.refl _,Y,Subset.refl _,by simp⟩
  | @insert i S h ih =>
    obtain ⟨U,s,V,t,a,b,g⟩ := ih
    obtain ⟨A,r,B,l,c,d,p⟩ := ForestQuietOrder.split U V (f i)
    refine ⟨A,r.trans s,B,l.trans t,?_,?_,?_⟩
    · rw [card_insert_of_notMem h,pow_succ,mul_assoc]
      exact a.trans (Nat.mul_le_mul_left _ c)
    · rw [card_insert_of_notMem h,pow_succ,mul_assoc]
      exact b.trans (Nat.mul_le_mul_left _ d)
    intro j e
    rcases mem_insert.mp e with rfl|m
    · exact p
    exact fun x hx y hy u hu v hv => g j m x (r hx) y (l hy) u (r hu) v (l hv)

open Lean in
run_cmd do
  let n := `ForestQuietMany.many
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestQuietOrder.split, `Finset.induction_on, `Finset.card_insert_of_notMem] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestQuietMany
