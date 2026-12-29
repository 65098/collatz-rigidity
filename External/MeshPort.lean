import StripMesh
import PortPair

namespace MeshPort
open GateTest OrbitWindows GuardRunStack PrimitiveRoots WordCover Filter StripMesh

def W (h x : ℕ) := 2^h ≤ x ∧ PortPair.Witness h x

theorem boundary {h x : ℕ} (p : W h x) : Boundary x := by
  obtain ⟨i,_,j,_,_,_,a,b⟩ := p.2
  exact ⟨(reach x i).mpr a,fun c => b ((reach (x+1) j).mp c)⟩

theorem split (h : ℕ) :
    LeakSeries.term h ≤ rate PortPair.exceptional h + rate W h := by
  unfold LeakSeries.term OrbitPower.shell rate
  rw [← add_div, ← Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply le_trans (GuardRunPack.split _ _ _)
  apply Nat.add_le_add_left
  unfold tally
  apply HubVariance.mono
  intro x l
  by_cases q : (2^h ≤ x ∧ Boundary x) ∧ ¬PortPair.exceptional h x
  · have w : W h x :=
      ⟨q.1.1, PortPair.boundary (by rw [pow_succ']; exact l) q.2 q.1.2⟩
    simp [bit,q,w]
  simp [bit,q]

theorem forced (bad : ∃ x, 0 < x ∧ ¬Converges x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ k in atTop, Good k →
      ε ≤ ∑ i ∈ Finset.range (width k), rate W (k+1+i) := by
  obtain ⟨c,p,u⟩ := StripMesh.forced bad
  have e : 0 < c/2 := by positivity
  obtain ⟨N,f⟩ := eventually_atTop.1
    ((tendsto_sum_nat_add (rate PortPair.exceptional)).eventually (gt_mem_nhds e))
  refine ⟨c/2,e,?_⟩
  filter_upwards [u,eventually_ge_atTop N] with k w l
  intro g
  have s := ((summable_nat_add_iff (k+1)).mpr PortPair.paid).sum_le_tsum
    (Finset.range (width k)) (fun _ _ => by unfold rate; positivity)
  have small : (∑ i ∈ Finset.range (width k), rate PortPair.exceptional (k+1+i)) < c/2 := by
    simpa only [Nat.add_comm (k+1)] using s.trans_lt (f (k+1) (by omega))
  have v := (w g).trans (Finset.sum_le_sum
    (s:=Finset.range (width k)) (fun i _ => split (k+1+i)))
  rw [Finset.sum_add_distrib] at v
  linarith

open Lean in
run_cmd do
  for (n,deps) in #[
      (`MeshPort.boundary, #[`WordCover.reach]),
      (`MeshPort.split, #[`GuardRunPack.split, `PortPair.boundary]),
      (`MeshPort.forced, #[`StripMesh.forced, `PortPair.paid, `MeshPort.split])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end MeshPort
