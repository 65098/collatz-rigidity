-- Lean 4.30.0-rc2. Exact collapse at step eight; the colour claim is only an equivalence.
import IslandNinePower
import IslandEight
namespace IslandEightPower
open IslandNine IslandNinePower IslandNineBand GuardRunStack CrossScale IslandRules AdjacentSmall
open GuardArmRange WordCover Classical
def Pattern (a b h t : ℕ) :=
  2^h≤t ∧ IslandGap.Wide (W a b h) h t ∧ Moderate h t ∧
  ∃ k, t=x k ∧ (∀ d<8, run (2*t) d ≠ run (2*t+2) d) ∧
    run (2*t) 8=162*k+20 ∧ run (2*t+1) 8=162*k+19 ∧ run (2*t+2) 8=162*k+20 ∧
    (Clean t ↔ diff (162*k+19))

theorem deep {a b : ℕ} (l : 9*b<a) : ¬Summable (rate (Pattern a b)) := by
  intro s
  apply moderatePower l
  apply Summable.of_nonneg_of_le (fun h => by unfold rate;positivity) _ s
  intro h
  unfold rate
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  unfold PrimitiveRoots.tally
  apply HubVariance.mono
  intro t _
  by_cases v : Q (W a b) h t
  · obtain ⟨p,j,_,_,w,m⟩ := v
    have e : t=x (t/256) := by unfold x;omega
    have z : Pattern a b h t := by
      refine ⟨p,w,m,t/256,e,?_⟩
      generalize t/256=k at *
      subst t
      obtain ⟨u,r,f,g⟩ := IslandEight.first k
      exact ⟨u,r,f,g,equiv k⟩
    simp [bit,z,Q,p,j,w,m]
    split <;> omega
  simp [bit,v]
#print axioms deep
end IslandEightPower
