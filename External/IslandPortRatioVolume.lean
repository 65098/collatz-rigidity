-- Lean 4.30.0-rc2. All pivot tables, not just a single shared low.
import IslandPortRatioSavings
namespace IslandPortRatioVolume
open IslandPortRatioRelay IslandPortRatioChain IslandPortRatioLevels IslandPortRatioMulti
open IslandPortRatioSavings GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkTotal
open ForestPivotPacking StripTriStamp StripTriGraph Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R V : Finset ℕ} {z y G : ℕ}
variable {P : ℕ → Port n}
theorem volume (a : 2^128≤n) (l : F.h k<F.h r)
    (g : ∀ v∈V, Chosen F j r k L R z v (P v))
    (s : Stack P V (F.h k) (F.h r) G) :
    V.card*N n*2^G ≤ (V.biUnion fun v => lows (P v)).card*2^(F.h r-F.h k) := by
  obtain ⟨_,b,p,u⟩ := budget s
  let U := V.biUnion fun v => lows (P v)
  let T := fun y => V.filter fun v => y∈lows (P v)
  have B : ∀ y, (T y).card≤b := by
    intro y
    have q : ∀ v∈T y, ∃ x∈(P v).S, low (P v) x=y :=
      fun v t => mem_image.mp (mem_filter.mp t).2
    choose! i t e using q
    exact bound a l (fun v m => g v (mem_filter.mp m).1)
      (fun v m => ⟨t v m,e v m⟩) (u i (T y) (filter_subset _ _))
  have m : V.card*N n≤U.card*b := by
    calc
      V.card*N n ≤ ∑ v∈V, (lows (P v)).card := by
        rw [← smul_eq_mul,← sum_const]
        apply sum_le_sum
        intro v t
        have h := g v t
        have d := (ForestCoreSync.matching h.1.1.1.1.1.1.1.1 (P v).c (P v).c).2
        unfold lows low
        rw [card_image_of_injOn d]
        exact h.1.1.1.2.2
      _ = ∑ v∈V, ∑ y∈U, if y∈lows (P v) then 1 else (0:ℕ) := by
        apply sum_congr rfl
        intro v t
        have e : U.filter (fun y => y∈lows (P v))=lows (P v) := by
          ext y
          exact ⟨fun r => (mem_filter.mp r).2,fun r => mem_filter.mpr ⟨mem_biUnion.mpr ⟨v,t,r⟩,r⟩⟩
        rw [← sum_filter,e];simp
      _ = ∑ y∈U, (T y).card := by
        rw [sum_comm]
        apply sum_congr rfl
        intro y _
        rw [← sum_filter];simp [T]
      _ ≤ U.card*b := by
        rw [← smul_eq_mul,← sum_const]
        exact sum_le_sum (fun y _ => B y)
  exact (Nat.mul_le_mul_right _ m).trans (by rw [mul_assoc];exact Nat.mul_le_mul_left _ p)
#print axioms volume
end
end IslandPortRatioVolume
