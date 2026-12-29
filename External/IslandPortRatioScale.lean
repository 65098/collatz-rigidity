-- Lean 4.30.0-rc2. Compare the shift price to the established rectangle threshold.
import IslandPortRatioCost
namespace IslandPortRatioScale
open ForestGateFamily ForestGateUniversal StripGateBridge StripGateClock
open IslandPortRatioShift IslandPortRatioRect IslandPortRatioCost
noncomputable section
theorem exactFee {n m k : ℕ} (a : 5000≤n) (p : InBlock k n) (s : k<m) :
    error n m k+1 = 2^(m-k+2)/2^gap ((n+2)^6)+3 := by
  obtain ⟨q,_,e⟩ := tune a p
  have t := p.1
  have b : height n≤k := by unfold height;omega
  have d : stop n k=k-height n+gap ((n+2)^6)+2 := by unfold stop;omega
  unfold error B
  rw [d,show k-height n+gap ((n+2)^6)+2=gap ((n+2)^6)+(k-height n+2) by omega,pow_add 2 (gap _)]
  have f : 16*2^(m-height n)=2^(m-k+2)*2^(k-height n+2) := by
    rw [show 16=2^4 by decide,← pow_add,← pow_add,show 4+(m-height n)=m-k+2+(k-height n+2) by omega]
  rw [f,Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)]
theorem obstruction {n m k : ℕ} (a : 5000≤n) (p : InBlock k n) (s : k<m)
    (g : gap ((n+2)^6)≤n/4+2) :
    2^(m-k-n/4) ≤ error n m k+1 := by
  rw [exactFee a p s]
  by_cases l : n/4≤m-k
  · apply le_trans _ (Nat.le_add_right _ 3)
    apply (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.sub_eq_zero_of_le (by omega : m-k≤n/4),pow_zero];exact le_trans (by decide : 1≤3) (Nat.le_add_left _ _)
#print axioms obstruction
end
end IslandPortRatioScale
