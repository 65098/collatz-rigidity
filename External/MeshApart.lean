import MeshPort
import IslandFinite
import TurnDeadline

namespace MeshApart
open CrossScale GateTest GuardRunStack PrimitiveRoots WordCover

/-- Test the two bounded descents and the absence of any encounter
of the original adjacent trajectories up to depth d. -/
def Apart (d h x : ℕ) : Prop :=
  2^h ≤ x ∧ ∃ i ≤ 6*h, ∃ j ≤ 6*h,
    run x i ≤ PortPair.limit h ∧ run (x+1) j ≤ PortPair.limit h ∧ IslandFinite.separate d x

instance (d h x : ℕ) : Decidable (Apart d h x) := by
  unfold Apart IslandFinite.separate
  infer_instance

theorem of_W {h x : ℕ} (p : MeshPort.W h x) (d : ℕ) : Apart d h x := by
  have b := MeshPort.boundary p
  obtain ⟨l,i,u,j,v,a,c,_⟩ := p
  exact ⟨l,i,u,j,v,a,c,fun s _ t _ => OrbitBoundary.disjoint b.1 b.2 s t⟩

theorem lower (h d : ℕ) : rate MeshPort.W h ≤ rate (Apart d) h := by
  unfold rate
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  unfold tally
  apply HubVariance.mono
  intro x _
  by_cases p : MeshPort.W h x
  · simp [bit,p,of_W p d]
  · simp [bit,p]

/-- Choose the clock once for the whole finite band, including its last
right neighbour. The same conclusion holds when the band is empty. -/
theorem zero (all : ∀ x, 0 < x → Converges x) (k D : ℕ) :
    ∃ d, (∑ i ∈ Finset.range D, rate (Apart d) (k+1+i)) = 0 := by
  obtain ⟨d,cap⟩ := TurnDeadline.common all (2*2^(k+D))
  refine ⟨d+1, Finset.sum_eq_zero ?_⟩
  intro i hi
  have b := Finset.mem_range.mp hi
  have u := Nat.mul_le_mul_left 2
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k+1+i ≤ k+D))
  have z : tally (Apart (d+1) (k+1+i)) (2*2^(k+1+i)) = 0 := by
    apply Nat.eq_zero_of_le_zero
    unfold tally
    apply FloorUnion.cover _ (fun _ _ => False)
    · rintro x l ⟨p,_,_,_,_,_,_,e⟩
      exact False.elim (cap x ((Nat.two_pow_pos _).trans_le p) (l.trans_le u)
        ⟨e d (Nat.le_succ d) d (Nat.le_succ d),e d (Nat.le_succ d) (d+1) le_rfl⟩)
    · intro i l; omega
  unfold rate
  rw [z,Nat.cast_zero,zero_div]

open Lean in
run_cmd do
  for (n,deps) in #[
      (`MeshApart.of_W, #[`MeshPort.boundary, `OrbitBoundary.disjoint]),
      (`MeshApart.lower, #[`MeshApart.of_W]),
      (`MeshApart.zero, #[`TurnDeadline.common, `MeshApart.Apart])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end MeshApart
