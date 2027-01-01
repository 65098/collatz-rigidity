import IslandEightPower
import UniformSchedule
namespace UniformEight
open IslandNine IslandNinePower IslandNineBand GuardRunStack CrossScale IslandRules AdjacentSmall
open GuardArmRange WordCover Classical
def pattern (R : ℕ → ℕ) (h t : ℕ) :=
  2^h≤t ∧ IslandGap.Wide (R h) h t ∧ Moderate h t ∧
  ∃ k, t=x k ∧ (∀ d<8, run (2*t) d ≠ run (2*t+2) d) ∧
    run (2*t) 8=162*k+20 ∧ run (2*t+1) 8=162*k+19 ∧ run (2*t+2) 8=162*k+20 ∧
    (Clean t ↔ diff (162*k+19))

theorem deep (R : ℕ → ℕ) (s0 : Summable (IslandEscape.activeRate R)) : ¬Summable (rate (pattern R)) := by
  intro s
  apply IslandNineBand.deep R s0
  apply Summable.of_nonneg_of_le (fun h => by unfold rate;positivity) _ s
  intro h
  unfold rate
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  unfold PrimitiveRoots.tally
  apply HubVariance.mono
  intro t _
  by_cases v : Q (R) h t
  · obtain ⟨p,j,_,_,w,m⟩ := v
    have e : t=x (t/256) := by unfold x;omega
    have z : pattern R h t := by
      refine ⟨p,w,m,t/256,e,?_⟩
      generalize t/256=k at *
      subst t
      obtain ⟨u,r,f,g⟩ := IslandEight.first k
      exact ⟨u,r,f,g,equiv k⟩
    simp [bit,z,Q,p,j,w,m]
    split <;> omega
  simp [bit,v]

theorem quarter {a b : ℕ} (l : 4*b<a) : ¬Summable (rate (IslandEightPower.Pattern a b)) :=
  deep (W a b) (ActiveWalk.Sharp.shiftedPower l)

theorem ladder (A V : ℕ → ℕ) (a : Monotone A) (p : ∀ j, 1≤A j) (w : Monotone V)
    (m : ∀ i, 2^i≤V (UniformQuarter.time A i))
    (b : ∀ j t, UniformQuarter.time A j≤t → t<UniformQuarter.time A (j+1) → V t<2^(j+1))
    (s : Summable (fun j => 1/(A j:ℝ))) :
    ¬Summable (rate (pattern (fun h => V (h+1)))) :=
  deep _ ((summable_nat_add_iff 1).mpr ((UniformQuarter.schedule A V a p w m b).mpr s))
#print axioms deep
#print axioms quarter
#print axioms ladder
end UniformEight
