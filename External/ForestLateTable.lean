import GuardDualPass
import ForestLateFree
import ForestLateTags
import StripTriGraph

namespace ForestLateTable
open GuardDualTable ForestGateFamily ForestDualGate ForestBucketGrid
open StripTriGraph StripTriStamp StripBucketJoint GateTest Finset Filter Classical
variable {n : ℕ} {S : Finset ℕ} {D : ℕ → Data n}

def Kept (S : Finset ℕ) (D : ℕ → Data n) :=
  Uniform S D ∧ (∀ i∈S, ForestLateJoint.All (D i) ∧ GuardDualPass.Test (D i)) ∧
  (∀ i∈S,∀ k∈S,∀ j,tag (D i) j=tag (D k) j) ∧
  ∃ W : Finset ℕ, S⊆W ∧ Large W D

private theorem charge {s u a b : ℕ} (v : s ≤ u*2^a) :
    (s+1)*2^b ≤ (u+1)*2^(a+b) := by
  rw [pow_add,← mul_assoc,add_mul u,one_mul]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add v (Nat.two_pow_pos _))

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∃ (S : Finset ℕ) (D : ℕ → Data n), Kept S D ∧
      2^bits n < (S.card+1)*2^(ForestLateTags.fee n+(ForestBucketBudget.charge n+1)) := by
  apply ((ForestBucketGrid.forced bad).and_eventually (eventually_ge_atTop (2^128))).mono
  rintro n ⟨⟨W,D,g,h⟩,a⟩
  obtain ⟨V,b,r,f,v⟩ := ForestLateJoint.trim a g h
  obtain ⟨U,l,m,t,k⟩ := ForestLateTags.trim r
  refine ⟨U,D,⟨m,fun i u => ⟨f i (l u),GuardDualPass.test (m.1.1.1.1 i u) (f i (l u))⟩,
    t,W,l.trans b,g,h⟩,v.trans_le ?_⟩
  exact charge (b:=ForestBucketBudget.charge n+1) k

theorem source (g : Kept S D) {i : ℕ} (u : i∈S) : eligible (D i) := by
  obtain ⟨W,l,b⟩ := g.2.2.2
  exact ⟨W,D,i,b,l u,rfl⟩

theorem inject (a : 5000≤n) (g : Kept S D) (j : Fin (n+1)) :
    Set.InjOn (fun i => hi (D i) j) S := by
  intro i u k v h
  have m := g.1.1.1.1
  have e := determine a (m.1 _ u) (m.1 _ v) (m.2.1 _ u _ v j).1 (g.2.2.1 _ u _ v j) h
  exact (ForestCoreSync.matching m j j).1 u v e.1

theorem actual (g : Kept S D) {i : ℕ} (u : i∈S) (j r k : Fin (n+1)) :
    Actual n ((D i).h j) ((D i).h r) ((D i).h k) (code (D i) j r k) ((D i).z j,(D i).v k) :=
  ⟨D i,j,r,k,source g u,rfl,rfl,rfl,rfl,rfl⟩

open GuardDualStrip (low)
theorem strict (a : 5000≤n) (g : Kept S D) {i k : ℕ} (u : i∈S) (v : k∈S)
    (l : low (D i)<low (D k)) (j : Fin (n+1)) : hi (D i) j < hi (D k) j := by
  have m := g.1.1.1.1
  have b := (m.2.1 i u k v j).1
  have f := (g.1.1.1.2 i u k v).1
  have x : X (D i) j < X (D k) j := by
    rw [GuardDualStrip.split (m.1 i u),GuardDualStrip.split (m.1 k v)]
    unfold GuardDualStrip.add
    rw [f,b]
    exact Nat.add_lt_add_right l _
  apply lt_of_le_of_ne
  · unfold hi StripGatePixel.digit
    rw [b]
    exact Nat.div_le_div_right x.le
  intro e
  have eq := inject a g j u v e
  exact l.ne (congrArg (fun t => low (D t)) eq)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestLateTable.forced, #[`ForestBucketGrid.forced, `ForestLateJoint.trim,
        `ForestLateTags.trim, `GuardDualPass.test]),
      (`ForestLateTable.source, #[`StripTriGraph.eligible]),
      (`ForestLateTable.inject, #[`StripTriStamp.determine, `ForestCoreSync.matching]),
      (`ForestLateTable.actual, #[`ForestLateTable.source, `StripTriGraph.Actual]),
      (`ForestLateTable.strict, #[`ForestLateTable.inject, `GuardDualStrip.split])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestLateTable
