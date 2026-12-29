-- Lean 4.30.0-rc2. No counterexample hypothesis. For GuardArmNine.wide use definitional equality.
import IslandNineBand
import ActivePower
namespace IslandNinePower
open IslandNineMass IslandNineBand IslandEscape GuardRunStack GuardArmRange PrimitiveRoots
open WordCover Classical AdjacentSmall

def W (a b h : ℕ) := ActiveWalk.window a b (h+1)
theorem paid {a b : ℕ} (l : 9*b<a) : Summable (activeRate (W a b)) :=
  ActiveWalk.shiftedPower l

theorem deep {a b : ℕ} (l : 9*b<a) :
    ¬Summable (rate (fun h t => P h t ∧ IslandGap.Wide (W a b h) h t)) := by
  intro s
  apply GuardArmRange.band _ (cut (W a b) (paid l))
  apply (summable_nat_add_iff 8).mp
  apply Summable.of_nonneg_of_le (fun i => by unfold rate;positivity) _ ((summable_nat_add_iff 8).mpr s)
  intro i
  unfold rate
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  unfold tally
  apply HubVariance.mono
  intro t _
  by_cases p : (P (i+8) t ∧ W a b (i+8)<gap (2*t) (i+8+1)) ∧ Moderate (i+8) t
  · have z := valid (by omega : 8 ≤ i+8) p.1.1 (W a b) p.1.2 p.2
    have e := z.2.2.2.2.1
    simp [bit,e,p.1.1,p.1.2,p.2]
  simp only [bit,if_neg p]
  exact Nat.zero_le _

theorem moderatePower {a b : ℕ} (l : 9*b<a) :
    ¬Summable (rate (Q (W a b))) := IslandNineBand.deep _ (paid l)
#print axioms deep
#print axioms moderatePower
end IslandNinePower
