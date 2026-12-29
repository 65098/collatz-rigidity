import ForestTriTreeJoint

namespace ForestTriTwinHit

def alt (f:ℕ→ℕ) (q j v:ℕ) :=
  f v%3^j=f q%3^j ∧ f v%3^(j+1)≠f q%3^(j+1)

theorem twin {f:ℕ→ℕ} {q j:ℕ} (w:Fin 4→ℕ) (A:∀ i,alt f q j (w i)) :
    ∃ i k:Fin 4,i≠k ∧ f (w i)%3^(j+1)=f (w k)%3^(j+1) := by
  let v := fun i => f (w i)%3^(j+1)
  have low (i) : v i%3^j=f q%3^j :=
    (Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 (Nat.le_succ j))).trans (A i).1
  have hi (i) : v i/3^j<3 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),mul_comm,←pow_succ]
    exact Nat.mod_lt _ (by positivity)
  let g : Fin 4 → Fin 3 := fun i => ⟨v i/3^j,hi i⟩
  have ne : ¬Function.Injective g := by
    intro G
    have := Fintype.card_le_of_injective g G
    simp at this
  unfold Function.Injective at ne
  push Not at ne
  obtain ⟨i,k,e,b⟩ := ne
  refine ⟨i,k,b,?_⟩
  have c : v i/3^j=v k/3^j := congrArg Fin.val e
  have t := Nat.mod_add_div (v i) (3^j)
  rw [low,←low k,c,Nat.mod_add_div] at t
  exact t.symm

theorem unique {f:ℕ→ℕ} {q j k v:ℕ} (X:alt f q j v) (Y:alt f q k v) : j=k := by
  have no {a b : ℕ} (U:alt f q a v) (V:alt f q b v) (l:a<b) : False :=
    U.2 ((show Nat.ModEq (3^b) (f v) (f q) from V.1).of_dvd (pow_dvd_pow 3 l))
  exact le_antisymm (le_of_not_gt (no Y X)) (le_of_not_gt (no X Y))

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTriTwinHit.twin, #[`Nat.mod_mod_of_dvd,`Fintype.card_le_of_injective]),
      (`ForestTriTwinHit.unique, #[`Nat.ModEq.of_dvd])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTriTwinHit
