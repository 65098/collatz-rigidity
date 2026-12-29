import LocalClock

namespace JointClock
open CrossScale Clock24 IslandRestart GateTest Filter

theorem unique {D x y i : ℕ} (a : First D x i) (b : First D y i) :
    odds x i = odds y i := by
  have le {u v : ℕ} (p : First D u i) (q : First D v i) : odds u i ≤ odds v i := by
    by_contra! l
    have g := Nat.mul_le_mul_right (2^D) (Nat.pow_le_pow_right (by decide : 0<3) l)
    rw [pow_succ',mul_assoc] at g
    have t := p.1.trans (IslandLadder.before q)
    have pos : 0 < 3^odds v i * 2^D := by positivity
    omega
  exact le_antisymm (le a b) (le b a)

def Shared (h : ℕ) (C : Finset (ℕ × ℕ)) :=
  ∃ I J a b : ℕ, ∀ p ∈ C, ∃ x, x < 2*2^h ∧ StripClockCost.keep h x ∧
    run x I = p.1 ∧ run (x+1) J = p.2 ∧ odds x I = a ∧ odds (x+1) J = b

theorem sharedAt {h I : ℕ} {C : Finset (ℕ × ℕ)} {t : StripLines.Tag} {a : ℝ}
    (w : ∀ p ∈ C, FixedClock.AtTime h (h/2) p t a I) (c : C.Nonempty) : Shared h C := by
  obtain ⟨e,r⟩ := c
  obtain ⟨y,J,_,_,_,_,l,u,g,_⟩ := w e r
  refine ⟨I,J,odds y I,odds (y+1) J,fun p q => ?_⟩
  obtain ⟨x,j,m,k,_,_,a,b,v,_⟩ := w p q
  have eq : j = J := by omega
  subst j
  exact ⟨x,m,k,a.2.2.2,b.2.2.2,unique a.2.2.1 l.2.2.1,unique b.2.2.1 u.2.2.1⟩

theorem joint {h : ℕ} {C : Finset (ℕ × ℕ)} (f : LocalClock.Family h C)
    (c : C.Nonempty) : Shared h C := by
  obtain ⟨_,_,_,_,t,_,_,_,_,I,w⟩ := f
  exact sharedAt w c

theorem frequent (bad : ∃ x, 0 < x ∧ ¬Converges x) (N : ℕ) :
    ∃ᶠ h : ℕ in atTop, ∃ C, LocalClock.Family h C ∧ N < C.card ∧ Shared h C := by
  apply (LocalClock.frequent bad N).mono
  rintro h ⟨C,f,u⟩
  exact ⟨C,f,u,joint f (Finset.card_pos.mp (by omega))⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`JointClock.unique, #[`IslandLadder.before]),
      (`JointClock.sharedAt, #[`JointClock.unique, `FixedClock.AtTime]),
      (`JointClock.joint, #[`JointClock.sharedAt, `LocalClock.Family]),
      (`JointClock.frequent, #[`LocalClock.frequent, `JointClock.joint])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end JointClock
