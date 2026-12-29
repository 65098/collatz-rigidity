import ForestBucketOrder
import ForestBucketCarry

namespace ForestBucketGrid
open GuardDualTable GuardDualSync GuardDualStrip GuardDualShift StripBucketJoint
open GateTest Finset Classical Filter ForestDualGate StripGateBuckets
variable {n : ℕ} {S : Finset ℕ} {D : ℕ → Data n}

def Uniform (S : Finset ℕ) (D : ℕ → Data n) :=
  Ordered S D ∧ (∀ i∈S, Safe (D i)) ∧
  ∀ i∈S, ∀ r∈S, ∀ j k, color (D i) j k = color (D r) j k

private theorem charge {s u a b : ℕ} (v : s ≤ u*2^a) :
    (s+1)*2^b ≤ (u+1)*2^(a+b) := by
  rw [pow_add,← mul_assoc,add_mul u,one_mul]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add v (Nat.two_pow_pos _))

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∃ (S : Finset ℕ) (D : ℕ → Data n), Uniform S D ∧
      2^bits n < (S.card+1)*2^(3*(n+1)+(extraFee n+fee n+1)) := by
  apply ((ForestBucketOrder.forced bad).and_eventually (eventually_ge_atTop 5000)).mono
  rintro n ⟨⟨S,D,g,c,r⟩,a⟩
  obtain ⟨U,t,o,b,v⟩ := ForestBucketCarry.trim a g
  refine ⟨U,D,⟨o,fun i w j k l => (own a (g.1.1.1 i (t w)) (c i (t w)) l).2,b⟩,r.trans_le ?_⟩
  exact charge (b:=extraFee n+fee n+1) v

theorem common {i : ℕ} {j k : Fin (n+1)} (g : Uniform S D) (u : i∈S)
    (l : (D i).h k < (D i).h j) :
    (S.image fun r => ((D r).z j,(D r).v k)) ⊆
      kernel n ((D i).h j) ((D i).h k) (color (D i) j k) := by
  intro e v
  obtain ⟨r,w,rfl⟩ := mem_image.mp v
  have m := g.1.1.1.2.1 i u r w
  rw [(m j).1,(m k).1] at l
  rw [(m j).1,(m k).1,g.2.2 i u r w j k]
  exact (mem_filter.mp (g.2.1 r w j k l)).1
open StripGateCore in
theorem volume {S : Finset ℕ} {D : ℕ → Data n} (g : Uniform S D) {i : ℕ} (u : i∈S) {j k : Fin (n+1)}
    (l : (D i).h k < (D i).h j) :
    S.card*(limit n ((D i).h j) ((D i).h k)+1) ≤ (kernel n ((D i).h j) ((D i).h k) (color (D i) j k)).card := by
  have m := g.1.1.1
  let c := color (D i) j k
  let h := (D i).h j
  let b := (D i).h k
  let F := fun r => StripGateCore.row (kernel n h b c) Prod.fst ((D r).z j,(D r).v k)
  have dis : Set.PairwiseDisjoint (S:Set ℕ) F := by
    intro r p t q e
    apply disjoint_left.mpr
    intro y a c
    exact e ((ForestCoreSync.matching m j k).1 p q
      ((mem_filter.mp a).2.symm.trans (mem_filter.mp c).2))
  have sub : S.biUnion F ⊆ kernel n h b c := by
    intro x g
    obtain ⟨r,_,v⟩ := mem_biUnion.mp g
    exact (mem_filter.mp v).1
  apply le_trans _ (card_le_card sub)
  rw [card_biUnion dis,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro r p
  exact ((spec n h b c).2.1 _ (ForestBucketGrid.common g u l (mem_image_of_mem _ p))).1


open Lean in
run_cmd do
  for (n,deps) in #[
      (``charge, #[`Nat.two_pow_pos]),
      (`ForestBucketGrid.forced, #[``charge, `ForestBucketOrder.forced, `ForestBucketCarry.trim, `StripBucketJoint.own]),
      (`ForestBucketGrid.common, #[`ForestBucketGrid.Uniform, `StripGateBuckets.kernel]),
      (`ForestBucketGrid.volume, #[`ForestBucketGrid.common, `StripGateBuckets.spec, `ForestCoreSync.matching])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestBucketGrid
