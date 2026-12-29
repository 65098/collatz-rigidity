import TimedFloor
namespace TimedTight
open Finset Classical CrossScale Filter Topology RapidWeights TimedClock TimedPush TimedFloor
noncomputable section
variable {M B : ℕ}

def deadline (M : ℕ) := limit M - bits M/800
def miss (M B : ℕ) := (Ico M (2*M)).filter (avoids B (deadline M))

theorem cover (h : H (bits M) ≤ M) (B : ℕ) :
    (miss M B).card ≤ (RapidShort.slow M).card +
      LoadSum.weight M (H (bits M)) (lost (bits M) B) := by
  unfold LoadSum.weight
  rw [←total]
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  intro x a
  obtain ⟨r,q⟩ := mem_filter.mp a
  by_cases u : x ∈ RapidShort.slow M
  · exact mem_union_left _ u
  obtain ⟨z,v,j⟩ := reaches (height _).1 h r u
  obtain ⟨_,i,w,f⟩ := mem_filter.mp j
  have e : avoids B (bits M/800) z := by
    rw [←f.1]
    exact shift q (by unfold deadline;omega)
  exact mem_union_right _ (mem_biUnion.mpr ⟨z,mem_filter.mpr ⟨v,e⟩,j⟩)

theorem tight (c : ℕ) :
    ∃ b : ℕ, 0<b ∧ ∀ᶠ M in atTop, ∀ B ≥ b, c*(miss M B).card < M := by
  obtain ⟨D,_,g⟩ := StreamScale.small (2*c)
  obtain ⟨b,r,y⟩ := sparse D
  refine ⟨b,r,?_⟩
  filter_upwards [g,RapidGoal.negligible (2*c),RapidLimit.large.eventually y,
    StreamScale.eventual (by decide : 1≤1)] with M z e q w
  intro B v
  obtain ⟨l,h⟩ := height (bits M)
  have d := (StreamLanding.below (w _ l h)).le
  have a := z _ l h (lost (bits M) B) (filter_subset ..) (q B v)
  linarith only [e,a,Nat.mul_le_mul_left (2*c) (cover d B)]

theorem tendsto {F : ℕ → ℕ} (p : Tendsto F atTop atTop) :
    Tendsto (fun M => ((miss M (F M)).card:ℝ)/M) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro x q
    exact Eventually.of_forall fun _ => q.trans_le (by positivity)
  intro ε q
  obtain ⟨c,f⟩ := exists_nat_gt (1/ε)
  have v : (0:ℝ)<c := lt_trans (by positivity) f
  obtain ⟨b,_,g⟩ := tight c
  filter_upwards [g,p.eventually (eventually_ge_atTop b),eventually_gt_atTop 0] with M a w h
  apply lt_trans _ ((one_div_lt q v).mp f)
  rw [div_lt_div_iff₀ (by positivity) v,one_mul,mul_comm]
  exact_mod_cast a _ w
#print axioms tendsto
end
end TimedTight
