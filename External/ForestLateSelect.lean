import ForestLateTable
import GuardDualLift
import StripTriUniform

namespace ForestLateSelect
open GuardDualTable ForestDualGate GateTest ForestBucketBudget ForestLateTable
open Finset Classical Filter StripTriGraph
variable {n : ℕ} {S : Finset ℕ} {D : ℕ → Data n}

def fee (n : ℕ) := ForestLateTags.fee n + (charge n+2)

private theorem pay {x s u b : ℕ} (v : s ≤ u*2^x) :
    (s+1)*2^b ≤ (u+1)*2^(x+b) := by
  rw [pow_add,← mul_assoc,add_mul u,one_mul]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add v (Nat.two_pow_pos _))

private theorem halve {A s u c b : ℕ} (h : A < (s+1)*2^(b+1))
    (r : s≤u+c) (z : c*2^(b+2)≤A) : A < (u+1)*2^(b+2) := by
  rw [show b+2=b+1+1 by omega,pow_succ 2 (b+1)] at z ⊢
  linarith only [z,h,Nat.mul_le_mul_right (2^(b+1)) r]

theorem refineTable (a : 2^128≤n) (g : Large S D) :
    ∃ U⊆S, Kept U D ∧ (∀ i∈U, GuardDualLift.Long (D i)) ∧
      2^bits n < (U.card+1)*2^fee n := by
  obtain ⟨V,t,m,f,q⟩ := ForestLateJoint.trim a g.1 g.2
  obtain ⟨W,b,v,w,r⟩ := GuardDualControl.trim m.1 (GuardDualLift.radius n)
  have e : 2^bits n < (W.card+1)*2^(charge n+2) := by
    exact halve q r (GuardDualLift.budget a)
  obtain ⟨U,l,u,c,k⟩ := ForestLateTags.trim (ForestLateIntersect.restrict m b)
  have sub : U⊆S := l.trans (b.trans t)
  refine ⟨U,sub,⟨u,fun i y => ⟨f i (b (l y)),GuardDualPass.test (v.1.1.1 i (l y))
    (f i (b (l y)))⟩,c,S,sub,g⟩,fun i y => GuardDualLift.lift (v.1.1.1 i (l y))
    (w i (l y)),e.trans_le ?_⟩
  exact pay (b:=charge n+2) k

theorem forced (reject : ℕ → Finset ℕ) (paid : Summable (StripGateClock.scaled reject))
    (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∃ (S : Finset ℕ) (D : ℕ → Data n), Kept S D ∧
      (∀ i∈S, GuardDualLift.Long (D i) ∧ ∀ j, X (D i) j ∉ reject ((D i).h j)) ∧
      2^bits n < (S.card+1)*2^fee n := by
  apply ((StripTriUniform.forced reject paid bad).and_eventually (eventually_ge_atTop (2^128))).mono
  rintro n ⟨⟨S,D,g,v⟩,a⟩
  obtain ⟨U,s,r,l,e⟩ := refineTable a g
  exact ⟨U,D,r,fun i w => ⟨l i w,v i (s w)⟩,e⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestLateSelect.refineTable, #[`ForestLateJoint.trim, `GuardDualControl.trim,
        `GuardDualLift.budget, `ForestLateTags.trim, `ForestLateIntersect.restrict,
        `GuardDualPass.test, `GuardDualLift.lift]),
      (`ForestLateSelect.forced, #[`StripTriUniform.forced, `ForestLateSelect.refineTable])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestLateSelect
