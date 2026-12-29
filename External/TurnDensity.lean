import BoundaryDensity
import TurnMesh
import Proofs.TurnDyadic

namespace TurnDensity
open OrbitPower GateTest

/-- A counterexample forces a square-root lower bound on the number of
oriented changes of convergence status in arbitrarily large dyadic shells. -/
theorem dyadic (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ C : ℕ, 0<C ∧ ∀ H : ℕ, ∃ h≥H, 2^h ≤ (C * shell (2^h))^2 := by
  obtain ⟨c,L,density⟩ := BoundaryDensity.both bad
  have cp : 0<c := by
    have v := (density (L+1) (by omega)).1
    by_contra! e
    rw [show c=0 by omega,zero_mul] at v
    omega
  refine ⟨5760*c,by omega,?_⟩
  intro H
  obtain ⟨q,large,dense⟩ := LogApprox.dense (2880*c + L + 2^H + 2)
  let m := (q*q).log2
  let N := 2^m
  have b : 2<q := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) large
  have base : 2880*c+L<q := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) large
  obtain ⟨big,qn,room,finish⟩ := TurnDyadic.scale (q:=q) (c:=c) (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) base) b cp
  change 2≤N at big
  change q≤N at qn
  change 4*N<q*(5*q) at room
  have hm : H≤m := (Nat.le_log2 (by positivity : q*q≠0)).mpr
    (Nat.le_trans (by omega : 2^H≤q) (Nat.le_mul_of_pos_left _ (by omega)))
  obtain ⟨yes,no⟩ := density N (Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_lt base)) qn)
  have bound := compress (TurnMesh.net b room dense) big yes no
    (by omega : q≤6*q) (by omega)
  refine ⟨2+m,by omega,?_⟩
  rw [Nat.pow_add,show (2:ℕ)^2=4 by decide]
  exact finish (shell (4*N)) bound

/-- Even a sub-square-root bound on the number of directed changes
would suffice. No such upper estimate is assumed by dyadic. -/
theorem criterion :
    (∀ x, 0<x → Converges x) ↔
    ∀ C : ℕ, ∃ H : ℕ, ∀ h≥H, (C * shell (2^h))^2 < 2^h := by
  constructor
  · intro all C
    refine ⟨0,fun h _ => ?_⟩
    have v : (fun t => 2^h≤t ∧ OrbitWindows.Boundary t) = (fun _ : ℕ => False) := by
      funext t
      exact propext ⟨fun a => a.2.2 (all _ (Nat.succ_pos _)),False.elim⟩
    have zero (n : ℕ) : PrimitiveRoots.tally (fun _ => False) n = 0 := by
      unfold PrimitiveRoots.tally
      induction n with
      | zero => rfl
      | succ n ih => rw [OddCharge.bill,ih];simp [WordCover.bit]
    unfold shell
    rw [v,zero,Nat.mul_zero]
    simp
  · intro small x p
    by_contra e
    obtain ⟨C,_,lower⟩ := dyadic ⟨x,p,e⟩
    obtain ⟨H,ub⟩ := small C
    obtain ⟨h,b,w⟩ := lower H
    exact Nat.not_lt_of_ge w (ub h b)

open Lean in
run_cmd do
  let env ← getEnv
  for n in #[`TurnDensity.dyadic, `TurnDensity.criterion, `LogApprox.irrational,
      `LogApprox.approx, `LogApprox.grid, `LogApprox.dense, `TurnMeshReal.localize,
      `TurnPath.thin, `TurnPath.step, `TurnMesh.mesh, `TurnMesh.net, `TurnBudget.total,
      `TurnDyadic.scale, `OrbitPower.compress] do
    let some ci := env.find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    if n == `TurnDensity.dyadic then
      for dep in #[`BoundaryDensity.both, `LogApprox.dense, `TurnDyadic.scale,
                   `TurnMesh.net, `OrbitPower.compress] do
        unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end TurnDensity
