import FixedClock
import ClockRoom
import LocalLine

namespace LocalClock
open FixedClock LocalPhase GateTest StripLines Filter GuardClockBands StripMesh
open IslandLadderLog StripClock

def Family (h : ℕ) (C : Finset (ℕ × ℕ)) :=
  ∃ R, Cluster h R ∧ C ⊆ R ∧ Aligned h (h/2) C ∧
  ∃ t ∈ palette h, ∃ a : ℝ, 1/2 ≤ a ∧ a ≤ 2 ∧ ∃ I : ℕ,
    ∀ e ∈ C, AtTime h (h/2) e t a I

theorem select {h N : ℕ} {R : Finset (ℕ × ℕ)} (l : 2^128≤h)
    (r : 2*(12*step h+5)*span h*N≤h) (c : Cluster h R) :
    ∃ C, Family h C ∧ N < C.card := by
  obtain ⟨B,u,b,v⟩ := LocalLine.select l c
  have p : B.Nonempty := by
    by_contra! e
    simp [e] at v
  obtain ⟨C,w,m,t,g,a,d,e,I,q⟩ := FixedClock.extract (StripSpan.half l).1 b p
  have aligned : Aligned h (h/2) C := by
    obtain ⟨⟨s,i,j⟩,o,f,k,y,z,x,T⟩ := b
    exact ⟨⟨fun a p => s a (w p),i.mono w,j.mono w⟩,
      fun x p y q => o x (w p) y (w q), f,k,y,z,x,fun a p => T a (w p)⟩
  refine ⟨C,⟨R,c,Finset.Subset.trans w u,aligned,t,g,a,d,e,I,q⟩,?_⟩
  by_contra! j
  have z := m.trans (Nat.mul_le_mul_left _ j)
  rw [mul_assoc] at r
  exact v.not_ge ((Nat.mul_le_mul_left _ z).trans r)

theorem frequent (bad : ∃ x, 0<x ∧ ¬Converges x) (N : ℕ) :
    ∃ᶠ h : ℕ in atTop, ∃ C, Family h C ∧ N < C.card := by
  obtain ⟨δ,p,K,g⟩ := LocalPhase.forced bad
  obtain ⟨J,b⟩ := eventually_atTop.mp (ClockRoom.room N)
  apply frequently_atTop.mpr
  intro H
  obtain ⟨k,a,l⟩ := (StripMesh.often.and_eventually
    (eventually_ge_atTop (K+J+H+2^128))).exists
  obtain ⟨T,u,v,_,t,_⟩ := g k (by omega) a
  have ne : T.Nonempty := by
    by_contra! r
    simp [GuardClockMeshCut.costOf,r] at v
    exact p.not_ge v
  obtain ⟨h,m⟩ := ne
  have := (Finset.mem_Ico.mp (u m)).1
  obtain ⟨R,c⟩ := t h m
  exact ⟨h,by omega,select (by omega) (b h (by omega)) c⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`LocalClock.select, #[`LocalLine.select, `FixedClock.extract, `StripSpan.half]),
      (`LocalClock.frequent, #[`LocalPhase.forced, `ClockRoom.room, `StripMesh.often,
        `LocalClock.select])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end LocalClock
