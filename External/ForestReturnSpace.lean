import ForestSplitResult

namespace ForestReturnSpace
open Finset FloorVisits Clock24 CrossScale

theorem space {A : Finset ℕ} {s m a z : ℕ}
    (h : ∀ x∈A, Landing (2^a) x z s ∧ odds x s=m) :
    3^m*(A.card-1)≤2^s*m := by
  rcases A.eq_empty_or_nonempty with e|H
  · simp [e]
  obtain ⟨x,X,l⟩ := exists_min_image A id H
  obtain ⟨y,Y,u⟩ := exists_max_image A id H
  have sub : A⊆Icc x y := fun i I => mem_Icc.mpr ⟨l i I,u i I⟩
  have c := card_le_card sub
  rw [Nat.card_Icc] at c
  have p := (GuardPackSpace.line (h x X).1 (h x X).2).2
  have q := (GuardPackSpace.line (h y Y).1 (h y Y).2).1
  apply (Nat.mul_le_mul_left _ (show A.card-1≤y-x by omega)).trans
  rw [Nat.mul_sub]
  omega

theorem suffix {C : Finset ℕ} {d u k p a z : ℕ} (D : d≤u)
    (L : ∀ x∈C,Landing (2^a) x z u ∧ odds x u=p ∧ odds x d=k) :
    3^(p-k)*((C.image fun x=>run x d).card-1)≤2^(u-d)*(p-k) := by
  apply space (a:=a) (z:=z)
  intro y Y
  obtain ⟨x,X,rfl⟩ := mem_image.mp Y
  obtain ⟨R,e,f⟩ := L x X
  obtain ⟨B,g⟩ := FloorVisits.label (r:=0) R D
  rw [e,f] at g
  exact ⟨B,by omega⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestReturnSpace.space, #[`GuardPackSpace.line,`Finset.exists_min_image,`Finset.exists_max_image,`Nat.card_Icc]),
      (`ForestReturnSpace.suffix, #[`ForestReturnSpace.space,`FloorVisits.label])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestReturnSpace
