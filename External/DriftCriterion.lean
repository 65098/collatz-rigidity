import DriftTest
import OrbitBirthPeaks
import Proofs.TurnDebit

namespace DriftCriterion
open GateTest DriftTest PrimitiveRoots OrbitPower AdjacentLagBudget WordCover

/-- Count the late pairs starting at b, ..., b+n-1. -/
def scan (b d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => scan b d n + if Late (b+n) d then 1 else 0

/-- The half-open dyadic shell [2^h, 2^(h+1)). -/
def count (h d : ℕ) := scan (2^h) d (2^h)

theorem scan_eq (b d n : ℕ) : scan b d n = cnt (fun x => Late x d) b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scan, ih, more]
    by_cases p : Late (b+n) d <;> simp [bit,p]

private theorem uniform {b : ℕ} (pos : 0 < b) (n : ℕ) (F : ℕ → ℕ → Prop)
    (u : ∀ x, 0 < x → ∃ D, ∀ d ≥ D, F x d) :
    ∃ D, ∀ d ≥ D, ∀ i < n, F (b+i) d := by
  induction n with
  | zero => exact ⟨0, fun _ _ i l => False.elim (Nat.not_lt_zero i l)⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨c,hc⟩ := u (b+n) (by omega)
    refine ⟨max a c, fun d hd i hi => ?_⟩
    by_cases e : i=n
    · exact e.symm ▸ hc d (by omega)
    exact ha d (by omega) i (by omega)

theorem vanishes (all : ∀ x, 0 < x → Converges x) (h : ℕ) :
    ∃ D, ∀ d ≥ D, count h d = 0 := by
  obtain ⟨D,u⟩ := uniform (Nat.two_pow_pos h) (2^h) (fun x d => ¬Late x d)
    (fun x p => early (all x p) (all (x+1) (by omega)))
  refine ⟨D, fun d hd => ?_⟩
  suffices v : ∀ n ≤ 2^h, scan (2^h) d n = 0 from v _ le_rfl
  intro n
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro l
    rw [scan, ih (by omega), if_neg (u d hd n (by omega))]

theorem dominates (h : ℕ) : ∃ D, ∀ d ≥ D, shell (2^h) ≤ count h d := by
  obtain ⟨D,u⟩ := uniform (Nat.two_pow_pos h) (2^h) (fun x d => Front x → Late x d) (by
    intro x p
    by_cases f : Front x
    · obtain ⟨D,v⟩ := late p (fun e => f.2 (e.mp f.1))
      exact ⟨D, fun d l _ => v d l⟩
    exact ⟨0, fun _ _ q => False.elim (f q)⟩)
  refine ⟨D, fun d hd => ?_⟩
  rw [TurnDebit.dyadic, count, scan_eq]
  apply HubVariance.mono
  intro i l
  by_cases f : Front (2^h+i)
  · simp [bit,f,u d hd i l f]
  · simp [bit,f]

theorem criterion : (∀ x, 0 < x → Converges x) ↔
    ∃ C H : ℕ, ∀ h ≥ H, ∀ D : ℕ, ∃ d ≥ D, h^2*count h d ≤ C*2^h := by
  constructor
  · intro all
    refine ⟨0,0,fun h _ D => ?_⟩
    obtain ⟨B,v⟩ := vanishes all h
    exact ⟨max B D, le_max_right _ _, by simp [v _ (le_max_left B D)]⟩
  · rintro ⟨C,H,u⟩ x p
    by_contra fail
    obtain ⟨h,l,v⟩ := OrbitBirthPeaks.almost (f := shell)
      (TurnSeries.not_summable ⟨x,p,fail⟩) C H
    obtain ⟨D,w⟩ := dominates h
    obtain ⟨d,r,s⟩ := u h l D
    exact (not_lt_of_ge ((Nat.mul_le_mul_left _ (w d r)).trans s)) v

open Lean in
run_cmd do
  let env ← getEnv
  for (n, deps) in #[
      (`DriftCriterion.scan_eq, #[`AdjacentLagBudget.more]),
      (``uniform, #[]),
      (`DriftCriterion.vanishes, #[``uniform, `DriftTest.early]),
      (`DriftCriterion.dominates, #[``uniform, `DriftTest.late, `TurnDebit.dyadic,
        `DriftCriterion.scan_eq]),
      (`DriftCriterion.criterion, #[`DriftCriterion.vanishes, `DriftCriterion.dominates,
        `OrbitBirthPeaks.almost, `TurnSeries.not_summable])] do
    let some ci := env.find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do
        throwError "Missing dependency {dep} for {n}"
    logInfo m!"Checked {n} {axs}"

end DriftCriterion
