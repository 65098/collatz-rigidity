import JointClock
import PencilRoom
import StripFiber

namespace ClockPencil
open StripLines StripClock StripFiber JointClock PhaseDensity GateTest
open GuardClockSix GuardClockBands GuardClockMeshCut StripMesh

theorem select {h : ℕ} {M : Finset (ℕ × ℕ)} (l : 2^128≤h)
    (m : PhaseMatching.Single h M) (d : 2^(h/2)<denom h*M.card) :
    ∃ T : Finset (ℕ × ℕ), Pencil h (h/2) T ∧ Shared h T ∧ 2^(h/4)<T.card := by
  have f := (StripSpan.half l).1
  obtain ⟨B,_,b,v⟩ := StripLines.select f m.1
  have u := d.trans_le (Nat.mul_le_mul_left _ v)
  have p : B.Nonempty := by
    by_contra! e
    simp [e] at u
  obtain ⟨C,w,g,t,_,a,_,_,I,r⟩ := FixedClock.extract f b p
  have s := u.trans_le (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ g))
  have c : C.Nonempty := by
    by_contra! e
    simp [e] at s
  have aligned : Aligned h (h/2) C := by
    obtain ⟨⟨z,i,j⟩,o,k,e,y,U,V,F⟩ := b
    exact ⟨⟨fun a p => z a (w p),i.mono w,j.mono w⟩,
      fun x p y q => o x (w p) y (w q), k,e,y,U,V,fun a p => F a (w p)⟩
  obtain ⟨T,i,q,z⟩ := StripFiber.extract f c aligned
  obtain ⟨A,J,X,Y,F⟩ := JointClock.sharedAt r c
  refine ⟨T,q,⟨A,J,X,Y,fun x e => F x (i e)⟩,?_⟩
  by_contra! n
  have y := z.trans (Nat.mul_le_mul_left _ n)
  have x := s.trans_le (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ y)))
  have room := PencilRoom.room l
  simp only [mul_assoc] at room
  exact x.not_ge room

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ δ : ℝ, 0<δ ∧ ∃ K : ℕ, ∀ k≥K, Good k → ∃ S : Finset ℕ, S⊆zone k ∧
      δ≤costOf S ∧ δ*k.sqrt≤S.card ∧
      (∀ h∈S, ∃ T : Finset (ℕ × ℕ), Pencil h (h/2) T ∧ Shared h T ∧ 2^(h/4)<T.card) ∧
      ∀ h∈S, ∀ j∈S, ∀ y, Used h y → Used j y → h=j := by
  obtain ⟨δ,p,K,f⟩ := PhaseDensity.forced bad
  refine ⟨δ,p,K,fun k a e => ?_⟩
  obtain ⟨S,u,v,w,t,z⟩ := f k a e
  refine ⟨S,u,v,w,?_,z⟩
  intro h m
  obtain ⟨l,M,r,d⟩ := t h m
  exact select l r d

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ClockPencil.select, #[`StripSpan.half, `StripLines.select, `FixedClock.extract,
        `StripFiber.extract, `JointClock.sharedAt, `PencilRoom.room]),
      (`ClockPencil.forced, #[`PhaseDensity.forced, `ClockPencil.select])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ClockPencil
