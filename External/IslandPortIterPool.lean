-- Lean 4.30.0-rc2. No monotonicity required of the price table.
import IslandPortIterLog
namespace IslandPortIterPool
open IslandPortIterLog GuardSourceTower Filter Classical
noncomputable section
variable (A : ℕ → ℕ)
def choices (n : ℕ) := (Finset.range (n+1)).filter fun g => delay A g ≤ n
def bound (n : ℕ) := (choices A n).sup id
def small (j : ℕ) := (DepthPool.pool j).filter fun y => delay A (StripWidths.gap j y) ≤ j+1

theorem ratePaid (p : Valid A) : Summable (fun n => ActiveWalk.rate (bound A n) n) := by
  apply IslandPortIterLog.paid A p
  filter_upwards [eventually_ge_atTop (delay A 0)] with n l
  have ne : (choices A n).Nonempty := ⟨0,Finset.mem_filter.mpr ⟨by simp,l⟩⟩
  obtain ⟨g,t,e⟩ := Finset.exists_mem_eq_sup (choices A n) ne id
  unfold bound;rw [e];exact (Finset.mem_filter.mp t).2

theorem paid (p : Valid A) : Summable (mass (small A)) := by
  apply Summable.of_nonneg_of_le (fun i => by unfold mass;positivity) _
    ((summable_nat_add_iff 1).mpr (ratePaid A p))
  intro h
  unfold mass ActiveWalk.rate
  rw [StripLaw.count]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro y v
  obtain ⟨u,e⟩ := Finset.mem_filter.mp v
  have a := GuardBloomCost.fitsPool h u
  have b : StripWidths.gap h y≤h+1 := by
    unfold StripWidths.gap AdjacentSmall.gap
    have := Competition.oddsBound y (h+1)
    have := Competition.oddsBound (y+1) (h+1)
    omega
  have s : StripWidths.gap h y∈choices A (h+1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),e⟩
  have q := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp u).1).1).2.1.1.2
  have t := AdjacentSmall.charge (x:=y) (t:=h+1) (R:=bound A (h+1))
    (fun z => q.2 (z.mp q.1)) (Finset.le_sup (f:=id) s)
  rw [Nat.mod_eq_of_lt (Finset.mem_range.mp a)] at t
  exact Finset.mem_filter.mpr ⟨a,t⟩
theorem iter (r : ℕ) : Summable (mass (small (price r))) := paid _ (valid r)
#print axioms iter
end
end IslandPortIterPool
