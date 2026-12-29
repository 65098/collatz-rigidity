import MeshPort
import GuardArmLayers

namespace MeshTest
open Filter GateTest CrossScale Clock24 GuardRunStack PrimitiveRoots WordCover

def Test (T h x : ℕ) : Prop :=
  2^h ≤ x ∧ ∃ i ≤ 6*h, ∃ j ≤ 6*h,
    run x i ≤ PortPair.limit h ∧ run (x+1) j ≤ PortPair.limit h ∧
    run (run x i) T ≤ 2 ∧ 2 < run (run (x+1) j) T

instance (T h : ℕ) : DecidablePred (Test T h) := by
  intro x
  unfold Test
  infer_instance

private theorem stable (y : ℕ) (p : 0 < y) :
    ∀ᶠ T in atTop, run y T ≤ 2 ↔ Converges y := by
  by_cases e : Converges y
  · obtain ⟨n,f⟩ := e
    filter_upwards [eventually_ge_atTop n] with T l
    have := GuardArmLayers.ready f l
    exact iff_of_true (by omega) ⟨n,f⟩
  filter_upwards with T
  refine iff_of_false (fun u => e ?_) e
  have b := GateTest.pos y T p
  rcases show run y T = 1 ∨ run y T = 2 by omega with g|g
  · exact ⟨T,g⟩
  exact ⟨T+1,by rw [run,g]; rfl⟩

/-- One clock suffices for every positive output within the given bound. -/
theorem uniform (B : ℕ) :
    ∀ᶠ T in atTop, ∀ y, 0 < y → y ≤ B → (run y T ≤ 2 ↔ Converges y) := by
  induction B with
  | zero => exact Eventually.of_forall (fun _ _ _ _ => by omega)
  | succ B ih =>
    filter_upwards [ih,stable (B+1) (Nat.succ_pos _)] with T a b
    intro y p l
    rcases eq_or_lt_of_le l with rfl|u
    · exact b
    exact a y p (by omega)

theorem point (h : ℕ) : ∀ᶠ T in atTop, Test T h = MeshPort.W h := by
  filter_upwards [uniform (PortPair.limit h)] with T f
  funext x
  apply propext
  constructor
  · rintro ⟨l,i,u,j,v,p,q,a,b⟩
    have z := (Nat.two_pow_pos h).trans_le l
    exact ⟨l,i,u,j,v,p,q,(f _ (GateTest.pos x i z) p).mp a,
      fun e => b.not_ge ((f _ (GateTest.pos _ j (Nat.succ_pos x)) q).mpr e)⟩
  · rintro ⟨l,i,u,j,v,p,q,a,b⟩
    have z := (Nat.two_pow_pos h).trans_le l
    exact ⟨l,i,u,j,v,p,q,(f _ (GateTest.pos x i z) p).mpr a,
      lt_of_not_ge fun e => b ((f _ (GateTest.pos _ j (Nat.succ_pos x)) q).mp e)⟩

theorem settled (k D : ℕ) :
    ∀ᶠ T in atTop, (∑ i ∈ Finset.range D, rate (Test T) (k+1+i)) =
      ∑ i ∈ Finset.range D, rate MeshPort.W (k+1+i) := by
  induction D with
  | zero => exact Eventually.of_forall fun _ => by simp
  | succ D ih =>
    filter_upwards [ih,point (k+1+D)] with T e p
    rw [Finset.sum_range_succ,Finset.sum_range_succ,e]
    unfold rate
    rw [p]

open Lean in
run_cmd do
  for (n,deps) in #[
      (`MeshTest.uniform, #[``stable]),
      (`MeshTest.point, #[`MeshTest.uniform, `MeshPort.W, `GateTest.pos]),
      (`MeshTest.settled, #[`MeshTest.point])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end MeshTest
