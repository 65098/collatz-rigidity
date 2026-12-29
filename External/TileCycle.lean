import IslandPortExact
import StripTiles
import ScaleMatching

namespace TileCycle
open GuardClockThin StripTiles IslandPortUnique Filter

theorem half {h y z : ℕ} (_l : 2^128 ≤ h) (e : ThinEdge h (h/2) y z) :
    ∃ u v, Exact h (h/2) y z u v :=
  StripTiles.labeled e

theorem label {h y z : ℕ} {u v : ℤ} (l : 2^128 ≤ h)
    (e : Exact h (h/2) y z u v) : Label (h/2) y z u v := by
  obtain ⟨x,i,j,_,a,b,c,d,f,rfl,rfl⟩ := e
  have s := StripSpan.small l
  exact IslandPortUnique.witness (StripSpan.half l).1 (by omega) a.1.1.1
    (fun w => a.2 (.inl w)) (fun w => a.2 (.inr w)) b c d f

theorem size {h y z : ℕ} {u v : ℤ} (l : 2^128 ≤ h)
    (e : Exact h (h/2) y z u v) : u.natAbs ≤ StripClock.span h := by
  have s := StripSpan.small l
  exact (StripTiles.data (StripSpan.half l).1 e le_rfl (by omega)).2.2.2

theorem cycle (ι : Type) [Fintype ι] :
    ∀ᶠ h : ℕ in atTop, ∀ (y z : ι → ℕ) (perm : Equiv.Perm ι) (u v U V : ι → ℤ),
      (∀ i, Exact h (h/2) (y i) (z i) (u i) (v i)) →
      (∀ i, Exact h (h/2) (y i) (z (perm i)) (U i) (V i)) →
      (∑ i, U i) = (∑ i, u i) ∧ (∑ i, V i) = (∑ i, v i) := by
  filter_upwards [IslandPortExact.room (Fintype.card ι),
    eventually_ge_atTop (2^128 : ℕ)] with h w l
  intro y z perm u v U V f g
  exact IslandPortExact.cycle y z perm u v U V
    (fun i => label l (f i)) (fun i => label l (g i))
    (fun i => size l (f i)) (fun i => size l (g i)) w.1 w.2

theorem permute (ι : Type) [Fintype ι] :
    ∀ᶠ h : ℕ in atTop, ∀ (y z : ι → ℕ) (perm : Equiv.Perm ι),
      (∀ i, ThinEdge h (h/2) (y i) (z i)) →
      (∀ i, ThinEdge h (h/2) (y i) (z (perm i))) →
      ∃ u v U V : ι → ℤ,
        (∀ i, Exact h (h/2) (y i) (z i) (u i) (v i)) ∧
        (∀ i, Exact h (h/2) (y i) (z (perm i)) (U i) (V i)) ∧
        (∑ i, U i) = (∑ i, u i) ∧ (∑ i, V i) = (∑ i, v i) := by
  filter_upwards [cycle ι, eventually_ge_atTop (2^128 : ℕ)] with h c l
  intro y z perm f g
  choose u v a using fun i => half l (f i)
  choose U V b using fun i => half l (g i)
  exact ⟨u,v,U,V,a,b,c y z perm u v U V a b⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`TileCycle.half, #[`StripTiles.labeled]),
      (`TileCycle.label, #[`IslandPortUnique.witness, `StripSpan.half]),
      (`TileCycle.size, #[`StripTiles.data]),
      (`TileCycle.cycle, #[`IslandPortExact.cycle, `IslandPortExact.room, `TileCycle.label, `TileCycle.size]),
      (`TileCycle.permute, #[`TileCycle.half, `TileCycle.cycle])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end TileCycle
