import SkewBudget

namespace GapCount
open IslandRestart IslandPortShear

theorem bound {S : Finset ℕ} {H D L : ℕ} {I J : ℕ → ℕ}
    (s : S ⊆ Finset.range (2^H))
    (p : ∀ x∈S, First D x (I x) ∧ First D (x+1) (J x) ∧
      max (I x) (J x) ≤ H ∧ L ≤ max (I x) (J x)-min (I x) (J x)) :
    S.card*2^L ≤ (S.image (fun x => skew x D (I x) (J x))).card * 2^H := by
  classical
  let U := fun x (_ : ℕ) => I x
  let V := fun x (_ : ℕ) => J x
  let f := fun x => skew x D (I x) (J x)
  have hi := SkewBudget.total (D:={D}) (I:=U) (J:=V) s (by
    intro x a d m
    obtain rfl := Finset.mem_singleton.mp m
    exact ⟨(p x a).1,(p x a).2.1⟩)
  have sub : S.image (SkewBudget.label {D} U V) ⊆
      (S.image f).image (fun z (_ : ↥({D} : Finset ℕ)) => z) := by
    intro z u
    obtain ⟨x,a,rfl⟩ := Finset.mem_image.mp u
    refine Finset.mem_image.mpr ⟨f x,Finset.mem_image_of_mem f a,?_⟩
    funext d
    obtain ⟨d,m⟩ := d
    obtain rfl := Finset.mem_singleton.mp m
    rfl
  apply le_trans _ (hi.trans (Nat.mul_le_mul_right _
    ((Finset.card_le_card sub).trans Finset.card_image_le)))
  rw [← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro x a
  apply Nat.pow_le_pow_right (by decide)
  obtain ⟨_,_,u,v⟩ := p x a
  rw [← Nat.card_Ico] at v
  apply v.trans
  apply Finset.card_le_card
  intro i m
  obtain ⟨b,c⟩ := Finset.mem_Ico.mp m
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (c.trans_le u),D,
    Finset.mem_singleton_self _,b,c⟩

open Lean in
run_cmd do
  let n := `GapCount.bound
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in [`SkewBudget.total, `Finset.card_image_le, `Nat.card_Ico] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end GapCount
