import ForestPairClasses

namespace ForestPairTransport
open ForestPairResult

theorem transport {s p m M z w z' w' : ℕ} (Z : z%3^p=z'%3^p) (W : w%3^p=w'%3^p)
    (F : Fits s p m M z w) : Fits s p m M z' w' := by
  obtain ⟨e,o,h,v⟩ := F
  have a := Nat.ModEq.mul_left (2^s) (show Nat.ModEq (3^p) z z' from Z)
  have b := Nat.ModEq.mul_left (2^s) (show Nat.ModEq (3^p) w w' from W)
  refine ⟨e,o,h,?_⟩
  rcases v with l|l
  · exact Or.inl (a.symm.trans (l.trans (b.add_right e)))
  · exact Or.inr (b.symm.trans (l.trans (a.add_right e)))

theorem distinct {s p m M z w : ℕ} (h : 2*limit s m M <3^p)
    (F : Fits s p m M z w) : z%3^p≠w%3^p := by
  intro eq
  obtain ⟨e,o,L,v⟩ := transport eq (w':=w) rfl F
  have u : e≤limit s m M := by unfold limit;omega
  have same : Nat.ModEq (3^p) (2^s*w) (2^s*w+e) := v.elim id id
  have zero : ForestPairUnique.Signed p (2^s*w) (2^s*w) 0 :=
    Or.inl (by rw [add_zero])
  have := ForestPairUnique.unique (e:=e) (Or.inl same) zero (by omega)
  omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestPairTransport.transport, #[`Nat.ModEq.mul_left,`Nat.ModEq.add_right]),
      (`ForestPairTransport.distinct, #[`ForestPairTransport.transport,`ForestPairUnique.unique])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestPairTransport
