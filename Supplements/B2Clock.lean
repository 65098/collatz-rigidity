import GuardLinkFlowClock
namespace B2Clock
open FloorVisits Clock24
theorem ratio {b x y z v t : ℕ} (p : Landing (2^b) x z t) (q : Landing (2^b) y v t)
    (r : 0<t) (s : 16*t≤2^b) (l : 4*x≤5*y) (u : 4*y≤5*x) :
    odds x t = odds y t :=
  le_antisymm (GuardLinkFlowClock.one q p r s u) (GuardLinkFlowClock.one p q r s l)

theorem directed :
    Landing (2^5) 33 25 2 ∧ Landing (2^5) 128 32 2 ∧ 16*2≤2^5 ∧
    4*33≤5*128 ∧ odds 128 2 < odds 33 2 := by
  refine ⟨⟨by decide,by decide,?_⟩,⟨by decide,by decide,?_⟩,by decide,by decide,by decide⟩
  all_goals
    intro i h
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> decide
#print axioms ratio
#print axioms directed
end B2Clock
