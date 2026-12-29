import Proofs.GuardTreeComplete
import Proofs.GuardSparse
import Proofs.GuardTwo
import GuardSwitch
import TwinDensity
import Proofs.AnyHigh
import Proofs.NonunitBasin
import GuardFront
import FreeFanCut

namespace GuardCriterion
open StableEntry FloorRoot PrimitiveRoots TwinDensity FreeFanCut SpineFan
open WordCover OddCharge Classical Clock24 CrossScale

private theorem compare {P Q : Nat → Prop} (h : ∀ x, P x → Q x) (N : Nat) :
    tally (fun i => P (N+i)) N ≤ tally (fun i => Q (N+i)) N := by
  unfold tally
  apply HubVariance.mono
  intro i _
  by_cases p : P (N+i)
  · simp [bit,p,h _ p]
  · simp [bit,p]

/-- The high target condition alone has positive mass even for convergent units. -/
theorem raw {a : Nat} (u : a%3≠0) (B : Nat) :
    ∃ C L : Nat, ∀ N≥L, N ≤ C*tally (fun i => Hits a (N+i) ∧
      HighMinimum a B (N+i)) N := by
  obtain ⟨b,o,v,r,g⟩ := AnyHigh.existsTarget u B
  obtain ⟨C,L,q⟩ := FloorRootDensity.shell b o v
  refine ⟨C,L,?_⟩
  intro N l
  have h : N ≤ C*tally (fun i => Hits b (N+i)) N := q N l
  exact Nat.le_trans h (Nat.mul_le_mul_left C
    (compare (P:=Hits b) (Q:=fun x => Hits a x ∧ HighMinimum a B x)
      (fun _ s => ⟨CycleArms.trans s r,g _ s⟩) N))

theorem unit {a : Nat} (u : a%3≠0) (B : Nat) :
    Small (GuardedHigh a B) ↔ ¬Guard a a := by
  constructor
  · intro small guard
    obtain ⟨C,L,q⟩ := raw u B
    obtain ⟨N,l,h⟩ := small C L
    have le := compare (P:=fun x => Hits a x ∧ HighMinimum a B x)
      (Q:=GuardedHigh a B) (fun _ s => ⟨s.1,(GuardFront.same s.1).mpr guard,s.2⟩) N
    exact Nat.not_lt_of_ge (Nat.le_trans (q N l) (Nat.mul_le_mul_left C le)) h
  · intro no C L
    refine ⟨L+1,by omega,?_⟩
    have none (i : Nat) : ¬GuardedHigh a B (L+1+i) :=
      fun h => no ((GuardFront.same h.1).mp h.2.1)
    have eq : tally (fun i => GuardedHigh a B (L+1+i)) (L+1)=0 := by
      unfold tally
      simp only [bit,if_neg (none _)]
      exact Competition.empty _
    rw [eq,Nat.mul_zero]
    omega

theorem exactCut (a B : Nat) :
    Small (GuardedHigh a B) ↔ a%3=0 ∨ ¬Guard a a := by
  by_cases u : a%3=0
  · refine ⟨fun _ => .inl u,?_⟩
    intro _ C L
    let N := C+L+1
    have h := Nat.le_trans (compare (P:=GuardedHigh a B) (Q:=Hits a)
      (fun _ v => v.1) N) (NonunitBasin.shell u N)
    exact ⟨N,by unfold N;omega,Nat.lt_of_le_of_lt (Nat.mul_le_mul_left C h)
      (by unfold N;omega)⟩
  · rw [unit u B,or_iff_right u]

theorem independent (a B D : Nat) :
    Small (GuardedHigh a B) ↔ Small (GuardedHigh a D) := by
  rw [exactCut,exactCut]

theorem collision {a : Nat} (u : a%3≠0) (B : Nat) :
    Small (GuardedHigh a B) ↔ ∃ y i t, y<a ∧ y%3≠0 ∧ run y i=run a t :=
  (unit u B).trans (GuardFront.failure (show Hits a a from ⟨0,rfl⟩))

theorem empty {a : Nat} (u : a%3≠0) (B : Nat) :
    Small (GuardedHigh a B) ↔ ∀ x, ¬GuardedHigh a B x :=
  (collision u B).trans (GuardSwitch.empty u).symm

theorem finite {a : Nat} (u : a%3≠0) (B : Nat) :
    Small (GuardedHigh a B) ↔ ∃ n, ¬GuardSwitch.Check a n := by
  rw [unit u B, GuardSwitch.pass]
  exact not_forall

theorem scan {a : Nat} (u : a%3≠0) (B : Nat) :
    Small (GuardedHigh a B) ↔ ∃ n, GuardTreeTest.scan a n n=false := by
  rw [finite u B]
  apply exists_congr
  intro n
  rw [← GuardTreeComplete.scanIff u]
  cases GuardTreeTest.scan a n n <;> simp

theorem four (B : Nat) :
    (∀ x, 0<x → GateTest.Converges x) ↔
      ∀ a, GuardTwo.Four a → Small (GuardedHigh a B) := by
  rw [GuardTwo.criterion]
  exact forall_congr' fun a => forall_congr' fun h =>
    (finite (a:=a) (by unfold GuardTwo.Four at h;omega) B).symm

theorem candidates (B : Nat) :
    (∀ x, 0<x → GateTest.Converges x) ↔
      ∀ a, GuardSparse.Candidates a → Small (GuardedHigh a B) := by
  rw [GuardSparse.criterion]
  apply forall_congr'
  intro a
  apply forall_congr'
  intro h
  have u : a%3≠0 := by
    have q := h.1
    unfold GuardTwo.Four at q
    omega
  rw [finite u B]
  constructor
  · rintro ⟨n,_,bad⟩
    exact ⟨n,bad⟩
  · rintro ⟨n,bad⟩
    exact ⟨n,Nat.lt_of_not_ge fun le => bad (GuardSparse.restrict h.2 le),bad⟩

open Lean in
run_cmd do
  let env ← getEnv
  for n in #[`GuardCriterion.candidates, `GuardSparse.criterion, `GuardSparse.shell,
    `GuardCriterion.empty, `GuardCriterion.finite, `GuardCriterion.four,
    `GuardCriterion.scan, `GuardTreeComplete.scanIff,
    `GuardCriterion.raw, `GuardCriterion.unit, `GuardCriterion.exactCut,
    `GuardCriterion.independent, `GuardCriterion.collision, `AnyHigh.existsTarget,
    `GuardFront.same, `NonunitBasin.shell] do
    let some ci := env.find? n | throwError "Missing {n}"
    unless ci.isTheorem do throwError "Not a theorem {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {axs}"
    logInfo m!"Checked {n} {axs}"
end GuardCriterion
