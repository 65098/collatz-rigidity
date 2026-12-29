-- Lean 4.30-rc2. No assumptions on the convergence colours of P.
import GuardArmRange
namespace GuardArmFilter
open GuardArmRange GuardRunPrefix GuardRunStack

def Full (P : ℕ → ℕ → Prop) (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (h t : ℕ) :=
  ((((IslandFilter.keep P M Z h t ∧ Strong h t) ∧ Dense h 0 t) ∧ Dense h 1 t) ∧
    Dense h 2 t) ∧ Safe (tilt h) h t

theorem transfer (P : ℕ → ℕ → Prop) (l : ∀ h t, P h t → 2^h≤t)
    (g : ¬Summable (rate P)) (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ)
    (room : ∀ h, M h≤2^(h/4)) : ¬Summable (rate (Full P M Z)) := by
  have a := IslandFilter.triple P l g M Z room
  have b := GuardRunStack.transfer _ (fun h t p => l h t p.1.1.1) a
  have c := GuardRunPrefix.transfer _ (fun h t p => l h t p.1.1.1.1) b 0
  have d := GuardRunPrefix.transfer _ (fun h t p => l h t p.1.1.1.1.1) c 1
  have e := GuardRunPrefix.transfer _ (fun h t p => l h t p.1.1.1.1.1.1) d 2
  exact GuardArmRange.transfer _ e tilt

theorem iffNonSum (P : ℕ → ℕ → Prop) (l : ∀ h t, P h t → 2^h≤t)
    (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (room : ∀ h, M h≤2^(h/4)) :
    ¬Summable (rate (Full P M Z)) ↔ ¬Summable (rate P) := by
  refine ⟨?_,fun g => transfer P l g M Z room⟩
  intro g s
  apply g
  apply Summable.of_nonneg_of_le (fun h => by unfold rate;positivity) _ s
  intro h
  unfold rate
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  unfold PrimitiveRoots.tally
  apply HubVariance.mono
  intro t _
  by_cases b : Full P M Z h t
  · have v : P h t := b.1.1.1.1.1.1.1.1
    simp [WordCover.bit,b,v]
  · simp [WordCover.bit,b]

#print axioms transfer
#print axioms iffNonSum
end GuardArmFilter
