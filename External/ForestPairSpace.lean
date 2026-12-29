import ForestReturnResult
import ForestPairLine
import Mathlib.Data.Nat.Dist

namespace ForestPairSpace
open Finset FloorVisits Clock24

variable {C : Finset ℕ} {X Y : ℕ → ℕ} {a s m z w i : ℕ}

theorem sharp (I : i∈C) (S : ∀ j∈C,X i+Y j=X j+Y i)
    (L : ∀ j∈C,Landing (2^a) (X j) z s ∧ odds (X j) s=m)
    (R : ∀ j∈C,Landing (2^a) (Y j) w s ∧ odds (Y j) s=m) :
    3*(3^m*((C.image X).card-1)+Nat.dist (2^s*z+3^m*Y i) (2^s*w+3^m*X i)+(3^m-2^m))≤2^s*m := by
  obtain ⟨l,A,u⟩ := exists_min_image C X ⟨i,I⟩
  obtain ⟨r,B,v⟩ := exists_max_image C X ⟨i,I⟩
  have sub : C.image X ⊆ Icc (X l) (X r) :=
    image_subset_iff.mpr fun j J => mem_Icc.mpr ⟨u j J,v j J⟩
  have c := card_le_card sub
  rw [Nat.card_Icc] at c
  have t := Nat.mul_le_mul_left (3^m) (show (C.image X).card-1+X l≤X r by
    have := u r B
    omega)
  have e := congrArg (fun x => 3^m*x) (S l A)
  have f := congrArg (fun x => 3^m*x) (S r B)
  simp only [mul_add] at e f t
  have L1 := ForestPairLine.line (L l A).1 (L l A).2
  have L2 := ForestPairLine.lower (L r B).1 (L r B).2
  have R1 := ForestPairLine.line (R l A).1 (R l A).2
  have R2 := ForestPairLine.lower (R r B).1 (R r B).2
  unfold Nat.dist
  omega

theorem space (I : i∈C) (S : ∀ j∈C,X i+Y j=X j+Y i)
    (L : ∀ j∈C,Landing (2^a) (X j) z s ∧ odds (X j) s=m)
    (R : ∀ j∈C,Landing (2^a) (Y j) w s ∧ odds (Y j) s=m) :
    3^m*((C.image X).card-1)+Nat.dist (2^s*z+3^m*Y i) (2^s*w+3^m*X i) ≤ 2^s*m := by
  have := sharp I S L R
  omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestPairSpace.sharp, #[`ForestPairLine.line,`ForestPairLine.lower,`Finset.exists_min_image,
        `Finset.exists_max_image,`Nat.card_Icc]),
      (`ForestPairSpace.space, #[`ForestPairSpace.sharp])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestPairSpace
