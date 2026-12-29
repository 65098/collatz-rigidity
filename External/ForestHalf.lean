import GuardWalkMass
import ForestMonotone

namespace ForestHalf
open ForestPairs GuardWalkMass GuardWalkProb Classical

def size (h : ℕ) := GuardRankNoise.size (StripNoise.radius h+1) (h+1)

theorem disjoint (h x t : ℕ) :
    Disjoint (hits h t x) ((Finset.range (2^t)).filter (Sync x (h+1) t)) := by
  apply Finset.disjoint_left.mpr
  intro r a b
  obtain ⟨j,_,y,p,eq⟩ := (Finset.mem_filter.mp a).2
  have c : OrbitWindows.Boundary y :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp p).1).1).2.1.1.2
  exact StripIntercept.never (fun v => c.2 (v.mp c.1)) _ _ ((Finset.mem_filter.mp b).2 y eq).1

theorem bound : ∃ C : ℕ, ∀ h x : ℕ, 2^128≤h → x∈DepthPool.pool h →
    ∀ W≥steps C (size h) (size h), 2*(hits h W x).card ≤ 2^W := by
  obtain ⟨C,a⟩ := existsClock
  refine ⟨C,?_⟩
  intro h x l p W b
  let m := size h
  let t := steps C m m
  have k := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp p).1).1).2
  obtain ⟨s,u,v⟩ := GuardRankNormal.pair l k
  have e : 1≤m := by unfold m size GuardRankNoise.size;omega
  have f : m≤m^2 := by simpa using Nat.pow_le_pow_right e (by decide : 1≤2)
  have half : Half x (h+1) t := by
    apply (cover u (a m m s v e f v.1)).trans
    apply Nat.mul_le_mul_left
    apply Finset.card_le_card
    intro r y
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp y).1,sync y⟩
  have h0 : 2*(hits h t x).card ≤ 2^t := by
    have incl : hits h t x ⊆ Finset.range (2^t) := Finset.filter_subset _ _
    have z := Finset.card_le_card (Finset.union_subset
      incl
      (Finset.filter_subset (Sync x (h+1) t) (Finset.range (2^t))))
    rw [Finset.card_union_of_disjoint (disjoint h x t),Finset.card_range] at z
    unfold Half at half
    omega
  have lt := Finset.mem_range.mp (GuardBloomCost.fitsPool h p)
  apply (Nat.mul_le_mul_left 2 (ForestMonotone.bound h x t W b lt)).trans
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ h0).trans_eq (by rw [← pow_add,Nat.add_sub_of_le b])

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestHalf.disjoint, #[`StripIntercept.never]),
      (`ForestHalf.bound, #[`ForestHalf.disjoint, `GuardRankNormal.pair, `GuardWalkProb.existsClock,
        `GuardWalkMass.cover, `GuardWalkMass.sync, `ForestMonotone.bound])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestHalf
