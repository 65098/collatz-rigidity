import ForestPairRead

namespace ForestPhaseCount
open Finset ForestPairUnique

theorem count {s p A l b : ℕ} {V:Finset ℕ}
    (h:∀ z∈V,∃ e:ℕ,l≤e ∧ e≤b ∧ Nat.ModEq (3^p) (2^s*z) (A+e)) :
    (V.image fun z=>z%3^p).card≤b+1-l := by
  let S := V.image fun z=>z%3^p
  have pick : ∀ t∈S,∃ z e : ℕ,z%3^p=t ∧ l≤e ∧ e≤b ∧ Nat.ModEq (3^p) (2^s*z) (A+e) := by
    intro t T
    obtain ⟨z,Z,rfl⟩ := mem_image.mp T
    obtain ⟨e,w⟩ := h z Z
    exact ⟨z,e,rfl,w⟩
  choose! z e E using pick
  rw [←Nat.card_Icc]
  apply card_le_card_of_injOn e
  · exact fun t T => mem_Icc.mpr ⟨(E t T).2.1,(E t T).2.2.1⟩
  intro i I j J eq
  have a := (E i I).2.2.2
  rw [eq] at a
  rw [←(E i I).1,←(E j J).1]
  exact Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow p s (by decide : Nat.Coprime 3 2))
    (a.trans (E j J).2.2.2.symm)

theorem triangle {N a b c i j k : ℕ} (H:i+j+k<3^N)
    (X:Signed N a b i) (Y:Signed N b c j) (Z:Signed N a c k) :
    i+j=k ∨ i+k=j ∨ j+k=i := by
  have join {a b c i j : ℕ} (x : Nat.ModEq (3^N) a (b+i))
      (y : Nat.ModEq (3^N) b (c+j)) : Signed N a c (i+j) := by
    left
    rw [add_comm i j,←add_assoc]
    exact x.trans (y.add_right i)
  have rev {a b i : ℕ} (x : Signed N a b i) : Signed N b a i := Or.symm x
  rcases X with x|x <;> rcases Y with y|y
  · exact Or.inl (ForestPairUnique.unique (join x y) Z H)
  · rcases Z with z|z
    · have := ForestPairUnique.unique (join z y) (Or.inl x) (by omega)
      omega
    · have := ForestPairUnique.unique (join z x) (Or.inl y) (by omega)
      omega
  · rcases Z with z|z
    · exact Or.inr (Or.inl (ForestPairUnique.unique (join x z) (Or.inl y) (by omega)))
    · exact Or.inr (Or.inr (ForestPairUnique.unique (join y z) (Or.inl x) (by omega)))
  · have := ForestPairUnique.unique (join y x) (rev Z) (by omega)
    omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestPhaseCount.count, #[`Finset.card_le_card_of_injOn,`Nat.ModEq.cancel_left_of_coprime]),
      (`ForestPhaseCount.triangle, #[`ForestPairUnique.unique,`Nat.ModEq.add_right])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestPhaseCount
