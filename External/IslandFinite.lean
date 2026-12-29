import IslandEscape

namespace IslandFinite
open GateTest CrossScale Clock24 PrimitiveRoots WordCover

def separate (d x : ℕ) := ∀ i ≤ d, ∀ j ≤ d, run x i ≠ run (x+1) j

def test (r m d t : ℕ) := 2^m ≤ t ∧ separate d (2*t) ∧ separate d (2*t+1) ∧
    IslandGap.Wide r m t

private def scan (P : ℕ → Prop) [DecidablePred P] : ℕ → ℕ
  | 0 => 0
  | n+1 => scan P n + if P n then 1 else 0

private theorem scan_eq (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    scan P n = tally P n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scan, ih]
    by_cases p : P n <;> simp [tally,OddCharge.bill,bit,p]

local instance (r m d : ℕ) : DecidablePred (test r m d) := by
  intro t
  unfold test separate IslandGap.Wide
  infer_instance

local instance (r m : ℕ) : DecidablePred (AdjacentSmall.active r m) := by
  intro t
  unfold AdjacentSmall.active SummitResidue.Bad
  infer_instance

def count (r m d : ℕ) := scan (test r m d) (2*2^m)
def total (r m d : ℕ) := count r m d + scan (AdjacentSmall.active r (m+1)) (2^(m+1))

private theorem apart {x : ℕ} (a : AdjacentSmall.diff x) (d : ℕ) : separate d x := by
  intro i _ j _ e
  apply a
  unfold Converges
  rw [reach x i,reach (x+1) j,e]

theorem lower (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (R : ℕ → ℕ) (m d : ℕ) :
    IslandEscape.count M Z R m ≤ count (R m) m d := by
  unfold count IslandEscape.count
  rw [scan_eq]
  unfold tally
  apply HubVariance.mono
  intro t _
  by_cases h : IslandEscape.safe M Z m t ∧ IslandGap.Wide (R m) m t
  · have a := AdjacentSmall.both (x:=t) h.1.1.1.1.2
    have u : test (R m) m d t := ⟨h.1.1.1.1.1,apart a.1 d,apart a.2 d,h.2⟩
    simp [bit,h,u]
  · simp [bit,h]

private theorem base (R : ℕ → ℕ) (m d : ℕ) :
    GuardRunIsland.triple (fun _ => 0) (fun _ _ => 0) m ≤ total (R m) m d := by
  unfold total
  rw [scan_eq]
  exact (IslandGap.split (R m) m (IslandEscape.safe (fun _ => 0) (fun _ _ => 0) m)
    (fun _ p => p.1.1.1)).trans (Nat.add_le_add_right (lower _ _ R m d) _)

private noncomputable def source := GuardRunIsland.triple (fun _ => 0) (fun _ _ => 0)

private theorem diverges (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ¬Summable (fun m : ℕ => (source m : ℝ)/2^m) :=
  GuardRunIsland.deep bad _ _ (fun _ => Nat.zero_le _)

theorem deep (bad : ∃ x, 0<x ∧ ¬Converges x) (R D : ℕ → ℕ) :
    ¬Summable (fun m : ℕ => (total (R m) m (D m) : ℝ)/2^m) := by
  intro s
  apply diverges bad
  apply Summable.of_nonneg_of_le (fun m => by positivity) _ s
  intro m
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast base R m (D m)

/-- A single shell works for every finite depth, even with an arbitrary gap threshold. -/
theorem peaks (bad : ∃ x, 0<x ∧ ¬Converges x) (C H : ℕ) :
    ∃ m≥H, ∀ r d : ℕ, C*2^m < m^2*total r m d := by
  have h : ¬Summable (OrbitBirthSeries.rate (fun n => source n.log2)) := by
    unfold OrbitBirthSeries.rate
    simpa only [Nat.log2_two_pow] using diverges bad
  obtain ⟨m,l,e⟩ := OrbitBirthPeaks.almost h C H
  rw [Nat.log2_two_pow] at e
  exact ⟨m,l,fun r d => lt_of_lt_of_le e (Nat.mul_le_mul_left _ (base (fun _ => r) m d))⟩

theorem sufficient (C H : ℕ)
    (small : ∀ m≥H, ∃ r d, m^2*total r m d ≤ C*2^m) :
    ∀ x, 0<x → Converges x := by
  intro x p
  by_contra n
  obtain ⟨m,l,e⟩ := peaks ⟨x,p,n⟩ C H
  obtain ⟨r,d,b⟩ := small m l
  exact (e r d).not_ge b

theorem widePeaks (bad : ∃ x, 0<x ∧ ¬Converges x) (R : ℕ → ℕ)
    (s : Summable (IslandEscape.activeRate R)) (C H : ℕ) :
    ∃ m≥H, ∀ d : ℕ, C*2^m < m^2*count (R m) m d := by
  obtain ⟨m,l,e⟩ := IslandEscape.peaks bad (fun _ => 0) (fun _ _ => 0)
    (fun _ => Nat.zero_le _) R s C H
  exact ⟨m,l,fun d => lt_of_lt_of_le e (Nat.mul_le_mul_left _ (lower _ _ R m d))⟩

theorem wideSufficient (R : ℕ → ℕ) (s : Summable (IslandEscape.activeRate R))
    (C H : ℕ) (small : ∀ m≥H, ∃ d, m^2*count (R m) m d ≤ C*2^m) :
    ∀ x, 0<x → Converges x := by
  intro x p
  by_contra n
  obtain ⟨m,l,e⟩ := widePeaks ⟨x,p,n⟩ R s C H
  obtain ⟨d,b⟩ := small m l
  exact (e d).not_ge b

open Lean in
run_cmd do
  let env ← getEnv
  for (n, dep) in #[(`IslandFinite.deep, ``base),
      (`IslandFinite.peaks, `OrbitBirthPeaks.almost),
      (`IslandFinite.sufficient, `IslandFinite.peaks),
      (`IslandFinite.widePeaks, `IslandEscape.peaks),
      (`IslandFinite.wideSufficient, `IslandFinite.widePeaks)] do
    let some ci := env.find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    unless ci.getUsedConstantsAsSet.contains dep do
      throwError "Missing dependency {dep} for {n}"
    logInfo m!"Checked {n} {axs}"

end IslandFinite
