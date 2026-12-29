import TurnDensity
import Proofs.OrbitCriterion

namespace TurnDeadline
open CrossScale Clock24 GateTest PrimitiveRoots WordCover OrbitCriterion

/-- The deadline can depend on the window. The right endpoint is included
in the convergence bound because the last comparison uses its successor. -/
theorem common (all : ∀ x, 0<x → Converges x) (N : ℕ) :
    ∃ d, ∀ t, 0<t → t<N → ¬ Miss d t := by
  have bound (t : ℕ) : ∃ b, ∀ i, (0<t ∧ run t i=1 ∧ ∀ j, run t j=1 → i≤j) → i≤b := by
    by_cases p : 0<t
    · obtain ⟨i,h⟩ := all t p
      exact ⟨i,fun _ g => g.2.2 i h⟩
    exact ⟨0,fun _ g => False.elim (p g.1)⟩
  obtain ⟨d,cap⟩ := PairTrace.bound _ bound N
  have near (t : ℕ) (p : 0<t) (l : t≤N) : run t d=1 ∨ run t d=2 := by
    obtain ⟨i,e,m⟩ := FloorUnion.least (all t p)
    have u := cap t l i ⟨p,e,m⟩
    rw [← Nat.add_sub_of_le u,shifted,e]
    exact GuardImpostor.pair _
  refine ⟨d,?_⟩
  rintro t p l ⟨b,c⟩
  have e := near t p l.le
  have f := near (t+1) (Nat.succ_pos _) l
  rw [run] at c
  rcases e with x|x <;> rcases f with y|y <;> rw [x,y] at b c <;> simp [T] at b c

theorem lower (N d : ℕ) :
    OrbitPower.shell N ≤ tally (fun t => N≤t ∧ Miss d t) (2*N) := by
  classical
  unfold OrbitPower.shell tally
  apply HubVariance.mono
  intro t _
  by_cases z : N≤t ∧ OrbitWindows.Boundary t
  · have e := OrbitBoundary.disjoint z.2.1 z.2.2
    have m : Miss d t := ⟨e _ _,e _ _⟩
    simp [bit,z,m]
  · simp [bit,z]

/-- Only finite comparisons are used in each dyadic shell. -/
theorem criterion :
    (∀ x, 0<x → Converges x) ↔
    ∀ C : ℕ, ∃ H : ℕ, ∀ h≥H, ∃ d,
      (C*tally (fun t => 2^h≤t ∧ Miss d t) (2*2^h))^2 < 2^h := by
  constructor
  · intro all C
    refine ⟨0,fun h _ => ?_⟩
    obtain ⟨d,ok⟩ := common all (2*2^h)
    refine ⟨d,?_⟩
    have zero : tally (fun t => 2^h≤t ∧ Miss d t) (2*2^h) = 0 := by
      apply Nat.eq_zero_of_le_zero
      unfold tally
      apply FloorUnion.cover _ (fun _ _ => False)
      · intro t l g
        exact False.elim (ok t (lt_of_lt_of_le (Nat.two_pow_pos h) g.1) l g.2)
      · intro i l; omega
    rw [zero,Nat.mul_zero,Nat.zero_pow (by decide : 0<2)]
    exact Nat.two_pow_pos h
  · intro small
    apply TurnDensity.criterion.mpr
    intro C
    obtain ⟨H,go⟩ := small C
    refine ⟨H,fun h l => ?_⟩
    obtain ⟨d,b⟩ := go h l
    exact lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.mul_le_mul_left C (lower (2^h) d)) 2) b

/-- Every pair of clocks in the rectangle is checked, including both
comparisons from Miss. -/
def noMeet (d t : ℕ) : Prop :=
  ∀ i≤d, ∀ j≤d+1, run t i ≠ run (t+1) j

noncomputable def Remaining (N d : ℕ) :=
  tally (fun t => N≤t ∧ noMeet d t) (2*N)

theorem sandwich (N d : ℕ) :
    OrbitPower.shell N ≤ Remaining N d ∧
    Remaining N d ≤ tally (fun t => N≤t ∧ Miss d t) (2*N) := by
  classical
  unfold OrbitPower.shell Remaining tally
  constructor
  · apply HubVariance.mono
    intro t _
    by_cases z : N≤t ∧ OrbitWindows.Boundary t
    · have e : noMeet d t := fun i _ j _ => OrbitBoundary.disjoint z.2.1 z.2.2 i j
      simp [bit,z,e]
    · simp [bit,z]
  · apply HubVariance.mono
    intro t _
    by_cases z : N≤t ∧ noMeet d t
    · have e : Miss d t := ⟨z.2 d le_rfl d (by omega),z.2 d le_rfl _ le_rfl⟩
      simp [bit,z,e]
    · simp [bit,z]

theorem asynchronous :
    (∀ x, 0<x → Converges x) ↔
    ∀ C : ℕ, ∃ H : ℕ, ∀ h≥H, ∃ d, (C*Remaining (2^h) d)^2 < 2^h := by
  constructor
  · intro all C
    obtain ⟨H,go⟩ := criterion.mp all C
    refine ⟨H,fun h l => ?_⟩
    obtain ⟨d,b⟩ := go h l
    exact ⟨d,lt_of_le_of_lt
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left C (sandwich (2^h) d).2) 2) b⟩
  · intro small
    apply TurnDensity.criterion.mpr
    intro C
    obtain ⟨H,go⟩ := small C
    refine ⟨H,fun h l => ?_⟩
    obtain ⟨d,b⟩ := go h l
    exact lt_of_le_of_lt
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left C (sandwich (2^h) d).1) 2) b

open Lean in
run_cmd do
  let env ← getEnv
  for n in #[`TurnDeadline.common, `TurnDeadline.lower, `TurnDeadline.criterion,
      `TurnDeadline.sandwich, `TurnDeadline.asynchronous] do
    let some ci := env.find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    if n == `TurnDeadline.criterion || n == `TurnDeadline.asynchronous then
      unless ci.getUsedConstantsAsSet.contains `TurnDensity.criterion do
        throwError "Missing dependency TurnDensity.criterion for {n}"
    logInfo m!"Checked {n} {axs}"

end TurnDeadline
