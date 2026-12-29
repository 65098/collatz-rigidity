import ForestOddEarlyJoint

namespace ForestSplitJump
open Clock24 Finset CrossScale

theorem jump {d k : ℕ} {C : Finset ℕ} {f : ℕ → ℕ}
    (P : ∀ x∈C,x%2^d=f x%2^d ∧ run x d%2≠run (f x) d%2)
    (S : ∀ x∈C,∀ y∈C,x+f y=y+f x)
    (K : ∀ x∈C,odds x d=k) :
    (∀ x∈C,∀ y∈C,run x d+run (f y) d=run y d+run (f x) d) ∧
      (C.image fun x=>run x d).card ≤
        2*(C.image fun x=>(run (f x) (d+1):ℤ)-(run x (d+1):ℤ)).card := by
  have step (x) (X : x∈C) :
      run x d=run (x%2^d) d+3^k*(x/2^d) ∧
      run (f x) d=run (x%2^d) d+3^k*(f x/2^d) := by
    have l := DeepFork.shadow (x%2^d) (x/2^d) d
    have r := DeepFork.shadow (x%2^d) (f x/2^d) d
    have z := Nat.mod_add_div (f x) (2^d)
    rw [←(P x X).1] at z
    rw [Nat.mod_add_div,K x X] at l
    rw [z,←l.1] at r
    exact ⟨by rw [l.2,l.1],r.2⟩
  have eq (x) (X : x∈C) (y) (Y : y∈C) :
      run x d+run (f y) d=run y d+run (f x) d := by
    have e : x/2^d+f y/2^d=y/2^d+f x/2^d := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos d)
      rw [mul_add,mul_add]
      have a := Nat.mod_add_div x (2^d)
      have b := Nat.mod_add_div y (2^d)
      have c := Nat.mod_add_div (f x) (2^d)
      have h := Nat.mod_add_div (f y) (2^d)
      rw [←(P x X).1] at c
      rw [←(P y Y).1] at h
      have := S x X y Y
      omega
    rw [(step x X).1,(step y Y).2,(step y Y).1,(step x X).2]
    linarith only [congrArg (fun z => 3^k*z) e]
  refine ⟨eq,?_⟩
  let A := C.image fun x => run x d
  let G := fun x => (run (f x) (d+1):ℤ)-(run x (d+1):ℤ)
  have rep : ∀ z∈A,∃ x∈C,run x d=z := fun _ h => mem_image.mp h
  choose! r R V using rep
  change A.card ≤ 2*(C.image G).card
  rw [←card_range 2,←card_product]
  apply card_le_card_of_injOn (fun z => (z%2,G (r z)))
  · exact fun z Z => mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),mem_image_of_mem _ (R z Z)⟩
  intro z Z w W e
  obtain ⟨a,b⟩ := Prod.mk.inj e
  have c := eq _ (R z Z) _ (R w W)
  have l := (P _ (R z Z)).2
  have m := (P _ (R w W)).2
  have s := V z Z
  have t := V w W
  simp only [G,run,T] at b
  split_ifs at b <;> omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestSplitJump.jump, #[`DeepFork.shadow,`Finset.card_le_card_of_injOn])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestSplitJump
