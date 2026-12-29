-- Lean 4.30.0-rc2. Explicit relative cover threshold.
import GuardClockHot
namespace GuardClockPower
open GuardClockHot GuardClockPortFloor GuardClockOneBand IslandPortTower
open IslandLadderLog GateTest Classical Filter
noncomputable section

def threshold (p : ℝ) (h : ℕ) :=
  (root h:ℝ)/(((6*step h+2:ℝ)*(6*h+1:ℝ))*((h:ℝ)+1)^p)

theorem compare {h : ℕ} (c : Cover h) (p : ℝ) :
    1/((h:ℝ)+1)^p < quoteAt c → threshold p h < fraction c := by
  have f : 1≤step h := Nat.mul_pos (by decide : 0<32768) (Nat.succ_pos _)
  have j : 1≤root h := Nat.sqrt_le_sqrt (by omega : 1≤depth h+step h)
  have a : (0:ℝ)<root h := by exact_mod_cast j
  unfold quoteAt GuardClockPortCost.bill threshold
  rw [div_lt_div_iff₀ (by positivity) a,div_lt_iff₀ (by positivity),one_mul]
  exact fun z => z.trans_eq (by ring)

theorem many (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ δ : ℝ, 0<δ ∧ ∀ p : ℝ, 1<p →
    ∃ K : ℕ, ∀ J≥K, ∀ c : ∀ i, Cover i,
      δ*J.sqrt≤((block J).filter fun h => threshold p h < fraction (c h)).card := by
  obtain ⟨δ,v,g⟩ := interval bad
  refine ⟨δ,v,fun p l => ?_⟩
  have s : Summable (fun h : ℕ => 1/((h:ℝ)+1)^p) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr l)
  obtain ⟨K,r⟩ := g _ (fun i => by positivity) s
  refine ⟨K,fun J a c => (r J a c).trans ?_⟩
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro i y
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp y).1,compare _ _ (Finset.mem_filter.mp y).2⟩

#print axioms many
end
end GuardClockPower
