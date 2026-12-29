import IslandPortSplit
import PathBudget

namespace SkewBudget
open IslandRestart IslandPortShear Classical
noncomputable section

/-- For each source, the union of crossed digit positions counts overlaps once. -/
def bits (H : ℕ) (D : Finset ℕ) (I J : ℕ → ℕ → ℕ) (x : ℕ) :=
  (Finset.range H).filter fun i => ∃ d ∈ D, min (I x d) (J x d) ≤ i ∧ i < max (I x d) (J x d)

def trace (I J : ℕ → ℕ → ℕ) (x d : ℕ) := skew x d (I x d) (J x d)

theorem bound {H : ℕ} {S D : Finset ℕ} {I J : ℕ → ℕ → ℕ}
    (s : S ⊆ Finset.range (2^H))
    (p : ∀ x∈S, ∀ d∈D, First d x (I x d) ∧ First d (x+1) (J x d))
    (q : ∀ x∈S, ∀ y∈S, ∀ d∈D, trace I J x d = trace I J y d) :
    (∑ x ∈ S, 2^(bits H D I J x).card) ≤ 2^H := by
  apply PathBudget.bound s (fun _ _ => Finset.filter_subset _ _)
  intro x a i b y c e
  obtain ⟨d,l,v,u⟩ := (Finset.mem_filter.mp b).2
  exact IslandPortSplit.splitBit e (p x a d l).1 (p y c d l).1
    (p x a d l).2 (p y c d l).2 v u (q x a y c d l)

def label (D : Finset ℕ) (I J : ℕ → ℕ → ℕ) (x : ℕ) (d : ↥D) := trace I J x d

theorem total {H : ℕ} {S D : Finset ℕ} {I J : ℕ → ℕ → ℕ}
    (s : S ⊆ Finset.range (2^H))
    (p : ∀ x∈S, ∀ d∈D, First d x (I x d) ∧ First d (x+1) (J x d)) :
    (∑ x ∈ S, 2^(bits H D I J x).card) ≤ (S.image (label D I J)).card * 2^H := by
  let f := label D I J
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := S.image f)
    (fun x hx => Finset.mem_image_of_mem f hx) (fun x => (2:ℕ)^(bits H D I J x).card)]
  rw [← smul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro z _
  apply bound ((Finset.filter_subset _ _).trans s) (fun x hx => p x (Finset.mem_filter.mp hx).1)
  intro x a y b d u
  exact congrFun ((Finset.mem_filter.mp a).2.trans (Finset.mem_filter.mp b).2.symm) ⟨d,u⟩

end

open Lean in
run_cmd do
  for (n,deps) in #[
      (`SkewBudget.bound, #[`PathBudget.bound, `IslandPortSplit.splitBit]),
      (`SkewBudget.total, #[`SkewBudget.bound, `Finset.sum_fiberwise_of_maps_to])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end SkewBudget
