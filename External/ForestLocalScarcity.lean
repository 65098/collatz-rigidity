-- Extends GuardLinkHeavy to fractional covers of the actual overlapping neighbourhood.
import GuardLinkHeavy
import IslandPortRatioAverage
namespace ForestLocalScarcity
open IslandPortRatioLocal ForestPivotPacking
open GuardLinkEnergy GuardLinkMean GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkCost
open GuardLinkTwinKeys GuardLinkLocalBins IslandPortRatioLevels Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R B : Finset ℕ} {z : ℕ}
variable {D : ℕ → Port n}
def cheap (F : Data n) (r k : Fin (n+1)) (D : ℕ → Port n) (R : Finset ℕ) (q : ℕ) :=
  R.filter fun v => Cover D (F.h k) (F.h r) (peers F r k D R v) q ∨ (nearby F r k D R v).card≤q ∨
    ∃ f, GuardLinkPacked.cluster n (F.h k) f ∧ GuardLinkPacked.fee F r k (src (D v)) f ≤ q
theorem bound (a : 2^128≤n) (l : F.h k<F.h r) (d : Ok F)
    (h : ∀ v∈R, Chosen F j r k L B z v (D v)) (q : ℕ) :
    (cheap F r k D R q).card*(N n-1)≤(used R D).card*q := by
  let T := fun v => ((D v).S.erase (D v).i).image (low (D v))
  let A := cheap F r k D R q
  have s (v) (p : v∈A) : T v ⊆ used R D := fun y t => mem_biUnion.mpr ⟨v,(mem_filter.mp p).1,t⟩
  have size (v) (p : v∈A) : N n-1≤(T v).card := by
    have g := h v (mem_filter.mp p).1
    have m := (ForestCoreSync.matching g.1.1.1.1.1.1.1.1 (D v).c (D v).c).2
    unfold T low
    rw [card_image_of_injOn (m.mono (coe_subset.mpr (erase_subset _ _))),card_erase_of_mem g.2.1]
    exact Nat.sub_le_sub_right g.1.1.1.2.2 _
  have cap (y : ℕ) : (A.filter fun v => y∈T v).card≤q := by
    let W := A.filter fun v => y∈T v
    by_cases p : W.Nonempty
    · have sub (v) (t : v∈W) : v∈R := (mem_filter.mp (mem_filter.mp t).1).1
      have own (v) (t : v∈W) : ∃ i∈(D v).S, low (D v) i=y := by
        obtain ⟨i,u,e⟩ := mem_image.mp (mem_filter.mp t).2
        exact ⟨i,(mem_erase.mp u).2,e⟩
      obtain ⟨w,t,o,c⟩ := GuardLinkPacked.pack a l d (fun v m => h v (sub v m)) own p
      rcases (mem_filter.mp (mem_filter.mp t).1).2 with path|b|⟨f,r,e⟩
      · have U (v) (m : v∈W) : y∈lows (D v) := mem_image.mpr (own v m)
        apply localBound a l (fun v m => h v (sub v m)) U _ path
        exact fun v m => mem_filter.mpr ⟨mem_filter.mpr ⟨sub v m,o v m⟩,
          not_disjoint_iff.mpr ⟨y,U w t,U v m⟩⟩
      · exact (card_le_card (show W⊆nearby F _ k D R w from
          fun v u => mem_filter.mpr ⟨sub v u,o v u⟩)).trans b
      exact (c f r).trans e
    change W.card≤q
    simp [not_nonempty_iff_eq_empty.mp p]
  have e (v) (t : v∈A) : T v=(used R D).filter fun y => y∈T v := by
    ext y
    exact ⟨fun p => mem_filter.mpr ⟨s v t p,p⟩,fun p => (mem_filter.mp p).2⟩
  calc
    A.card*(N n-1)≤∑ v∈A,(T v).card := by rw [←smul_eq_mul,←sum_const];exact sum_le_sum size
    _ = ∑ y∈used R D,(A.filter fun v => y∈T v).card := by
      simp_rw [card_filter]
      rw [sum_comm]
      exact sum_congr rfl fun v t => (congrArg card (e v t)).trans (card_filter ..)
    _ ≤ (used R D).card*q := by
      rw [←smul_eq_mul,←sum_const]
      exact sum_le_sum fun y _ => cap y
theorem scarce (a : 2^128≤n) (l : F.h k<F.h r) (d : Ok F)
    (h : ∀ v∈R, Chosen F j r k L B z v (D v)) {C : ℕ}
    (p : 1<N n) (u : (used R D).card≤C*(N n-1)) (q : ℕ) :
    (cheap F r k D R q).card≤C*q := by
  apply Nat.le_of_mul_le_mul_right _ (show 0<N n-1 by omega)
  rw [mul_right_comm]
  exact (bound a l d h q).trans (Nat.mul_le_mul_right _ u)
end

open Lean in
run_cmd do
  for (n, deps) in #[
      (`ForestLocalScarcity.bound, #[`ForestCoreSync.matching, `GuardLinkPacked.pack,
        `IslandPortRatioLocal.localBound, `Finset.sum_comm]),
      (`ForestLocalScarcity.scarce, #[`ForestLocalScarcity.bound])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestLocalScarcity
