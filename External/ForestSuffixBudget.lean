import ForestSuffixOrder
namespace ForestSuffixBudget
open GuardDualFuture ForestGateFamily GuardDualTable StripPoolAfter StripPoolClock
open StripNearTest StripPreSpan StripPoolCharge FloorVisits CrossScale Clock24 Finset

/-- Each edge may choose its own observation time, including its worst excursion. -/
theorem budget {n m : ℕ} (a : 2^128≤n) (x z t p d : ℕ → ℕ)
    (land : ∀ i≤m, z i∈shell n ∧ Landing (2^height n) (x i) (z i) (t i) ∧ t i≤M n)
    (edge : ∀ i<m, Strong n (z i) (z (i+1)) ∧ Close (4*prec n) (x i) (x (i+1)) ∧
      t i+p i=t (i+1)+p (i+1) ∧ p i+d i≤early n ∧ p (i+1)+d i≤early n)
    (ord : ∀ i<m, odds (x i) (t i)+odds (z i) (p i) <
      odds (x (i+1)) (t (i+1))+odds (z (i+1)) (p (i+1))) :
    let C := fun i => odds (x i) (t i)+odds (z i) (p i)
    let G := fun i h => odds (z i) (p i+h)-odds (z i) (p i)
    C 0 + m + (∑ i ∈ range m, (G i (d i)-G (i+1) (d i))) ≤ C m := by
  intro C G
  have mono (w r h : ℕ) : odds w r ≤ odds w (r+h) := by
    induction h with
    | zero => exact le_rfl
    | succ h ih => rw [Nat.add_succ,odds]; omega
  suffices ∀ k≤m,C 0+k+(∑ i ∈ range k, (G i (d i)-G (i+1) (d i)))≤C k from this m le_rfl
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro h
    obtain ⟨Z,L,b⟩ := land k (by omega)
    obtain ⟨V,R,c⟩ := land (k+1) h
    obtain ⟨S,H,E,F,J⟩ := edge k h
    have O := ord k h
    have W := ForestSuffixOrder.persist a S Z V L R b c E H O (d k) F J
    have bound : C k+1+(G k (d k)-G (k+1) (d k)) ≤ C (k+1) := by
      have := mono (z k) (p k) (d k)
      have := mono (z (k+1)) (p (k+1)) (d k)
      unfold C G
      omega
    rw [sum_range_succ]
    have := ih (by omega)
    omega
open Lean in
run_cmd do
  let n := `ForestSuffixBudget.budget
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestSuffixOrder.persist, `Finset.sum_range_succ, ``odds] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestSuffixBudget
