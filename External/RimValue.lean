import RimBounds
namespace RimValue
open Finset RimStake RimSlope RimLaw RimBounds
noncomputable section

set_option maxHeartbeats 1800000 in
theorem band : 1315/10368 ≤ κ ∧ κ ≤ 101/648 := by
  have a := bracket 3
  have b : floorSum 3 = 1315/10368 ∧ roofSum 3 = 101/648 := by
    norm_num [floorSum,roofSum,sum_range_succ,pot,show 2^3 = (8:ℕ) by decide,
      z,last,cap,range_add_one,sup_insert,RimSlope.slope,Clock24.odds,CrossScale.run,CrossScale.T]
  exact ⟨b.1.ge.trans a.1,a.2.trans b.2.le⟩
#print axioms band
end
end RimValue
