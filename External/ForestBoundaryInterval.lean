import IslandPortLowShare
import Proofs.OrbitBoundary

namespace ForestBoundaryInterval
open IslandPortLowShare ForestLiveRate GuardSourceTower Finset Classical

theorem count {S : Finset ℕ} {j w : ℕ} (s : S ⊆ edge j) (l : w≤j)
    (d : ∀ x∈S, ∀ y∈S, y-x<2^(j+1-w)) :
    S.card ≤ (livePool (j-w)).card := by
  let N := 2^(j-w+1)
  have close : ∀ x∈S, ∀ y∈S, y-x<N := by
    unfold N
    rw [show j-w+1=j+1-w by omega]
    exact d
  have le : ∀ x∈S, ∀ y∈S, x%N=y%N → x≤y → y≤x := by
    intro x hx y hy e a
    have v : N ∣ y-x := (Nat.modEq_iff_dvd' a).mp e
    by_contra! b
    exact (close x hx y hy).not_ge (Nat.le_of_dvd (by omega) v)
  apply card_le_card_of_injOn (fun x => x%N)
  · intro x hx
    obtain ⟨_,_,p,q⟩ := mem_filter.mp (s hx)
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),
      SummitResidue.project (OrbitBoundary.disjoint p q _ _)⟩
  intro x hx y hy e
  rcases le_total x y with a|a
  · exact le_antisymm a (le x hx y hy e a)
  exact le_antisymm (le y hy x hx e.symm a) a

theorem bound : ∃ C : ℝ, 0≤C ∧ ∀ {S : Finset ℕ} {j w : ℕ}, S ⊆ edge j → 2*w≤j →
    (∀ x∈S, ∀ y∈S, y-x<2^(j+1-w)) →
    ((S.card:ℝ)/(livePool j).card)*2^w ≤ C := by
  obtain ⟨C,c,h⟩ := ForestLiveRate.bound
  refine ⟨16*C,by positivity,?_⟩
  intro S j w s l d
  have lo := ForestLiveFloor.bound j
  have hi := h (j-w)
  have a := ForestDepthRate.scale (j:=j) (i:=w) (by omega)
  have u : mass livePool (j-w) ≤ 16*C*mass livePool j := by
    calc
      _ ≤ mass livePool (j-w)*(8*(1+(j.sqrt:ℝ))*mass livePool j) :=
        le_mul_of_one_le_right (by unfold mass; positivity) lo
      _ ≤ mass livePool (j-w)*(8*(2*(1+((j-w).sqrt:ℝ)))*mass livePool j) := by
        have n : 0≤mass livePool j := by unfold mass; positivity
        have n' : 0≤mass livePool (j-w) := by unfold mass; positivity
        gcongr
      _ = 16*(mass livePool (j-w)*(1+((j-w).sqrt:ℝ)))*mass livePool j := by ring
      _ ≤ _ := by have n : 0≤mass livePool j := by unfold mass; positivity
                  gcongr
  have pos : 0<(livePool j).card := by
    by_contra! n
    norm_num [mass,Nat.eq_zero_of_le_zero n] at lo
  unfold mass at u
  rw [show j+1=(j-w+1)+w by omega, pow_add _ (j-w+1) w, ← mul_div_assoc,
    div_le_div_iff₀ (by positivity) (by positivity), ← mul_assoc, mul_right_comm] at u
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (count s (by omega) d))
    (by positivity : (0:ℝ)≤2^w)).trans (le_of_mul_le_mul_right u (by positivity))

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestBoundaryInterval.count, #[`OrbitBoundary.disjoint, `SummitResidue.project]),
      (`ForestBoundaryInterval.bound, #[`ForestBoundaryInterval.count,`ForestLiveFloor.bound,
        `ForestLiveRate.bound,`ForestDepthRate.scale])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestBoundaryInterval
