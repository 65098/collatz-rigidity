import ForestJumpRatio
import ForestJumpBins
namespace ForestJumpColumns
open ForestGateFamily ForestPoolPairs GuardDualTable IslandPortRatioRelay
open GuardLinkJumpSafe GuardLinkJumpBatch GuardLinkJump StripTriStamp
open Finset Classical CrossScale Clock24
noncomputable section
variable {n : ℕ} {P Q : Pair n}
def stamp (P : Pair n) (j : Col n) : Fin 4 → ℕ :=
  ![ForestJumpRatio.odd P j false, ForestJumpRatio.odd P j true,
    ForestJumpRatio.clock P j false, ForestJumpRatio.clock P j true]

theorem bounded (p : real P) (j : Col n) (b : Fin 4) : stamp P j b≤6*(n+2)^6 := by
  have ok : Ok (row P) := (p.1.2.2.2.2.2.2.1 P.v p.2.2).2.2.1.1
  have u := Nat.mul_le_mul_left 6 (ok.2 j).1.2
  have v := (ok.2 j).2.2.2.2
  have g : ∀ x t, odds x t≤t := by
    intro x t
    induction t with
    | zero => exact le_rfl
    | succ t ih => rw [odds];omega
  fin_cases b
  · exact (g _ _).trans (v.1.trans u)
  · exact (g _ _).trans (v.2.1.trans u)
  · exact v.1.trans u
  · exact v.2.1.trans u

theorem columns (a : 2^128≤n) (p : real P) :
    ∃ W : Finset (Col n), n/2^100<W.card ∧
      ∀ j∈W,∀ l∈W,∀ b : Bool,∀ x y : ℕ,
        ∃ u v : ℤ,0<u ∧ 0<v ∧ ratio (slot P x y j b) (slot P x y l b) u v ∧
          ∀ (Q : Pair n) (X Y d : ℕ), height n/20000≤d → rule P Q x y X Y d →
          changeAt P Q x y X Y j b →
          (changeAt P Q x y X Y l b ↔ v*(slot P x y l b).Y=u*(slot P x y j b).Y) := by
  obtain ⟨W,w,h⟩ := ForestJumpBins.bins a (stamp P) (bounded p)
  refine ⟨W,w,?_⟩
  intro j r l t b x y
  have m := h j r l t
  have q := h l t j r
  obtain ⟨u,v,U,V,e,g⟩ := ForestJumpRatio.small (d:=height n/20000) P x y j l b
    (by cases b; exact m 0; exact m 1) (by cases b; exact q 0; exact q 1)
    (by cases b; exact m 2; exact m 3) (by cases b; exact q 2; exact q 3)
  refine ⟨u,v,U,V,e,?_⟩
  intro Q X Y d D R c
  exact R j b l b c u v U V e (g.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by decide : (1:ℤ)≤2) D) (Int.natCast_nonneg _)))
end

open Lean in
run_cmd do
  for (n, deps) in #[
      (`ForestJumpColumns.bounded, #[`ForestJumpColumns.stamp, ``odds]),
      (`ForestJumpColumns.columns, #[`ForestJumpColumns.bounded,
        `ForestJumpBins.bins, `ForestJumpRatio.small, `GuardLinkJumpBatch.rule])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestJumpColumns
