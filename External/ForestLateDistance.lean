import ForestLateBudget
import GuardDualDistance

namespace ForestLateDistance
open GuardDualTable ForestGateFamily ForestLateBudget Classical Finset FloorVisits IslandPortGateDest
open GuardDualLate (Far)
open CrossScale hiding T

variable {n : ℕ}

def Separated (L : ℕ) (F : Data n) := ∀ j l,F.h l+9≤F.h j →
    ∀ t≤L, ∀ u≤L, (∀ i<t, 2*(K n*L)≤run (F.z j) i) →
    (∀ i<u, 2*(K n*L)≤run (F.v l) i) →
    run (F.z j) t+L<run (F.v l) u ∨ run (F.v l) u+L<run (F.z j) t

theorem last {x t B : ℕ} (p : B≤x) (h : ∀ i<t, 2*B≤run x i) : B≤run x t := by
  cases t with
  | zero => exact p
  | succ t =>
    have := h t (Nat.lt_succ_self _)
    rw [run,CrossScale.T];split <;> omega

theorem start {F : Data n} (a : 2^128≤n) (d : Ok F) (j : Fin (n+1)) :
    K n*T n≤F.z j ∧ K n*T n≤F.v j := by
  obtain ⟨h,b,m,t,_⟩ := d.2 j
  have l := (mem_filter.mp (StripGateDual.edgeOf (mem_filter.mp b).1)).2.1
  have g : 2^height n<X F j := (Nat.pow_lt_pow_right (by decide : 1<2)
    (show height n<F.h j by have := h.1;unfold height;omega)).trans_le l
  have c := ForestLateBudget.start a
  have z {x y i} (p : Landing (2^height n) x y i) (r : 2^height n < x) : K n*T n≤y := by
    have w : 0 < i := by
      cases i with
      | zero => have e : x=y := p.1;have := p.2.1;omega
      | succ i => omega
    have := highSide p w
    omega
  exact ⟨z m g,z t (by omega)⟩

theorem distance {F : Data n} (a : 2^128≤n) (d : Ok F) (f : Far (K n) (T n) F)
    {L : ℕ} (e : L≤T n) : Separated L F := by
  intro j l h t b u g v w
  have m := Nat.mul_le_mul_left (K n) e
  apply GuardDualDistance.wide (last (m.trans (start a d j).1) v)
    (last (m.trans (start a d l).2) w)
  intro q
  apply f j l h
  exact ⟨t,b.trans e,u,g.trans e,
    fun i r => (Nat.mul_le_mul_left (K n) b).trans (by have := v i r;omega),
    fun i r => (Nat.mul_le_mul_left (K n) g).trans (by have := w i r;omega),q⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestLateDistance.last, #[`CrossScale.run]),
      (`ForestLateDistance.start, #[`ForestLateBudget.start, `IslandPortGateDest.highSide]),
      (`ForestLateDistance.distance, #[`ForestLateDistance.start, `ForestLateDistance.last,
        `GuardDualDistance.wide, `GuardDualLate.Far])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestLateDistance
