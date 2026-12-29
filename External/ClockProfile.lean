import EightControl
import GapSeries
import SparseFilter
import SpreadSeries
import IslandCopySeries
import TenJoint

namespace ClockProfile
open GuardRunStack GapsOften Filter

def profile (a b : ℕ) (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (C : ℕ → ℕ) (h t : ℕ) :=
  ((TenJoint.selected a b M Z h t ∧ ¬IslandCopyCount.Copy (cut h) t) ∧
    SpreadSeries.Far h t) ∧ C h * occ (ActiveWalk.window a b) h t < h+1

def control (a b : ℕ) (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (C : ℕ → ℕ) (h t : ℕ) :=
  ((GuardArmFilter.Full (EightControl.Core a b) M Z h t ∧ ¬IslandCopyCount.Copy (cut h) t) ∧
    SpreadSeries.Far h t) ∧ C h * occ (ActiveWalk.window a b) h t < h+1

/-- The same sequence works for both families, without assuming that
the centre of a control triple has a different convergence status. -/
theorem both {a b : ℕ} (l : 4*b < a) :
    ∃ C : ℕ → ℕ, Tendsto C atTop atTop ∧
      ∀ (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ), (∀ h, M h ≤ 2^(h/4)) →
        ¬Summable (rate (control a b M Z C)) ∧
        ((∃ x, 0 < x ∧ ¬GateTest.Converges x) → ¬Summable (rate (profile a b M Z C))) := by
  let E := fun c h => GapsOften.exception (ActiveWalk.window a b) h c
  obtain ⟨C,g,keep⟩ := SparseFilter.diagonal E (GapSeries.power l)
  have aux (Q : ℕ → ℕ → Prop) (sub : ∀ h t, Q h t → 2^h≤t ∧ GapsOften.Admissible h t)
      (d : ¬Summable (rate Q)) :
      ¬Summable (rate (fun h t => ((Q h t ∧ ¬IslandCopyCount.Copy (cut h) t) ∧
        SpreadSeries.Far h t) ∧ C h * occ (ActiveWalk.window a b) h t < h+1)) := by
    let P := fun h t => (Q h t ∧ ¬IslandCopyCount.Copy (cut h) t) ∧ SpreadSeries.Far h t
    have q : ¬Summable (rate P) := SpreadSeries.retain _ (IslandCopySeries.retain _ d)
    have eq : (fun h t => P h t ∧ C h * occ (ActiveWalk.window a b) h t < h+1) =
        (fun h t => P h t ∧ ¬E (C h) h t) := by
      funext h t
      apply propext
      constructor
      · exact fun v => ⟨v.1,fun u => Nat.not_le_of_gt v.2 u.2.2⟩
      · rintro ⟨v,w⟩
        have y := sub h t v.1.1
        exact ⟨v,Nat.lt_of_not_ge fun e => w ⟨y.1,y.2,e⟩⟩
    have u := keep P q
    rw [← eq] at u
    exact u
  refine ⟨C,g,fun M Z room => ⟨aux _ ?_ (EightControl.control l M Z room),
    fun bad => aux _ ?_ (TenJoint.deep l bad M Z room)⟩⟩
  · intro h t p
    have y := EightControl.pattern p
    exact ⟨y.1,Or.inr ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) y.2.1.1,
      Nat.lt_of_le_of_lt (Nat.zero_le _) y.2.1.2⟩⟩
  · intro h t p
    have y := (TenJoint.unpack p).1
    exact ⟨y.1,Or.inl y.2.1.1⟩

/-- One sequence controls the fraction of small gaps for every admissible list. -/
theorem deep {a b : ℕ} (l : 4*b < a) :
    ∃ C : ℕ → ℕ, Tendsto C atTop atTop ∧
    ∀ (_bad : ∃ x, 0 < x ∧ ¬GateTest.Converges x)
      (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ), (∀ h, M h ≤ 2^(h/4)) →
      ¬Summable (rate (profile a b M Z C)) := by
  obtain ⟨C,g,u⟩ := both l
  exact ⟨C,g,fun bad M Z room => (u M Z room).2 bad⟩

open PrimitiveRoots AdjacentSmall WordCover

/-- Count both strict inequalities on the inclusive interval [⌈h/2⌉, h]. -/
noncomputable def wideCount (K : ℕ → ℕ) (h x : ℕ) :=
  tally (fun t => h ≤ 2*t ∧ K t < gap (2*x) t ∧ K t < gap (2*x+1) t) (h+1)

theorem partition (K : ℕ → ℕ) (h x : ℕ) :
    wideCount K h x + occ K h x = h/2+1 := by
  have aux (n : ℕ) :
      tally (fun t => h ≤ 2*t ∧ K t < gap (2*x) t ∧ K t < gap (2*x+1) t) n +
      tally (fun t => h ≤ 2*t ∧ GapsOften.Small K t x) n = n-(h+1)/2 := by
    unfold tally
    induction n with
    | zero => simp [OddCharge.bill]
    | succ n ih =>
      rw [OddCharge.bill,OddCharge.bill]
      dsimp only [GapsOften.Small,bit] at ih ⊢
      split <;> split <;> omega
  unfold wideCount occ
  rw [aux]
  omega

theorem wideExact (K : ℕ → ℕ) (h x : ℕ) :
    wideCount K h x = h/2+1 - occ K h x := by
  have := partition K h x
  omega

private theorem lower {K : ℕ → ℕ} {C : ℕ → ℕ} {h x : ℕ}
    (p : C h * occ K h x < h+1) (pos : 0<C h) :
    h/2+1 - h/(C h) ≤ wideCount K h x := by
  rw [wideExact]
  have u : occ K h x ≤ h / (C h) := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [Nat.mul_comm]
    exact Nat.le_of_lt_succ p
  omega

theorem wideLower {a b M Z C h x} (p : profile a b M Z C h x) (pos : 0<C h) :
    h/2+1 - h/(C h) ≤ wideCount (ActiveWalk.window a b) h x :=
  lower p.2 pos

theorem controlLower {a b M Z C h x} (p : control a b M Z C h x) (pos : 0<C h) :
    h/2+1 - h/(C h) ≤ wideCount (ActiveWalk.window a b) h x :=
  lower p.2 pos

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ClockProfile.deep, #[`ClockProfile.both]),
      (`ClockProfile.both, #[`EightControl.control, `EightControl.pattern, `SparseFilter.diagonal, `GapSeries.power, `TenJoint.deep,
        `TenJoint.unpack, `SpreadSeries.retain, `IslandCopySeries.retain]),
      (`ClockProfile.partition, #[`GapsOften.occ, `ClockProfile.wideCount]),
      (`ClockProfile.wideExact, #[`ClockProfile.partition]),
      (``lower, #[`ClockProfile.wideExact]),
      (`ClockProfile.wideLower, #[``lower, `ClockProfile.profile]),
      (`ClockProfile.controlLower, #[``lower, `ClockProfile.control])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ClockProfile
