import StripLines
import MatchingClass

namespace FixedClock
open StripLines StripClock StripClockCost IslandPortCharge IslandPortPhase
open IslandLadderLog GuardClockReuse

def AtTime (h n : ℕ) (p : ℕ × ℕ) (t : Tag) (a : ℝ) (I : ℕ) :=
  ∃ x j, x<2*2^h ∧ keep h x ∧ I≤6*h ∧ j≤6*h ∧
    Cell h (step h) (h-(n+step h)) ((h-n).sqrt^2) 0 p.1 I x ∧
    Cell h (step h) (h-(n+step h)) ((h-n).sqrt^2) 1 p.2 j x ∧
    I+span h=t.1+j ∧
    (scale (h-n) x I ≤ scale (h-n) (x+1) j ↔ t.2.1=1) ∧
    a=factor (h-n) x I j ∧
    (t.2.2:ℝ)≤p.2-a*p.1+(6*step h+2:ℝ) ∧
    (p.2:ℝ)-a*p.1+(6*step h+2:ℝ)<t.2.2+1

theorem onLine {h n I : ℕ} {p : ℕ × ℕ} {t : Tag} {a : ℝ}
    (g : AtTime h n p t a I) : OnLine h n p t a := by
  obtain ⟨x,j,w⟩ := g
  exact ⟨x,I,j,w⟩

theorem extract {h n : ℕ} {B : Finset (ℕ × ℕ)}
    (l : Fits h n) (b : Aligned h n B) (p : B.Nonempty) :
    ∃ C ⊆ B, B.card ≤ span h*C.card ∧ ∃ t ∈ palette h, ∃ a : ℝ,
      1/2 ≤ a ∧ a ≤ 2 ∧ ∃ I : ℕ, ∀ e ∈ C, AtTime h n e t a I := by
  obtain ⟨t,m,a,v,w,g⟩ := b.2.2
  obtain ⟨A,q⟩ := StripClock.window h (h-n)
  have witness (e : ℕ × ℕ) : ∃ k : Fin (span h), e ∈ B → AtTime h n e t a (A+k.val) := by
    by_cases r : e ∈ B
    · obtain ⟨x,i,j,u,s,c,d,f,z⟩ := g e r
      have l₁ := l.2.1
      have l₂ := l.2.2
      have m₁ : 0 < step h := Nat.mul_pos (by decide : 0<32768) (Nat.succ_pos _)
      have o := StripClock.place m₁ f.2.1 (fun y => s.2 (.inl y)) (by omega) f.2.2.1
      simp only [show h-(n+step h)+step h=h-n by omega] at o
      have r₁ := q i o
      refine ⟨⟨i-A,by omega⟩,fun _ => ?_⟩
      dsimp only
      rw [Nat.add_sub_of_le r₁.1]
      exact ⟨x,j,u,s,c,d,f,z⟩
    exact ⟨⟨0,by unfold span; omega⟩,fun z => (r z).elim⟩
  choose F good using witness
  obtain ⟨C,sub,_,size,e,_,same⟩ := MatchingClass.extract b.1 p F
  refine ⟨C,sub,size,t,m,a,v,w,A+(F e).val,fun x hx => ?_⟩
  rw [← same x hx]
  exact good x (sub hx)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`FixedClock.onLine, #[`FixedClock.AtTime, `StripLines.OnLine]),
      (`FixedClock.extract, #[`StripClock.window, `StripClock.place, `MatchingClass.extract])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end FixedClock
