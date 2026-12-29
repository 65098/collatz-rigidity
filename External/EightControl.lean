import ActiveJoin
import GuardArmDelay
import IslandEightPower

namespace EightControl
open GuardArmFilter GuardRunStack IslandNinePower CrossScale Clock24

/-- Retain the signed odd-count difference and the first outer meeting
on the same triple. Neither property specifies the centre's colour. -/
def Core (a b h t : ℕ) : Prop :=
  GuardArmDelay.Base a b h t ∧ IslandEightPower.Pattern a b h t

theorem package {a b h t : ℕ} (l : 8 ≤ h) (p : IslandNineMass.P h t)
    (g : W a b h < AdjacentSmall.gap (2*t) (h+1)) (m : GuardArmRange.Moderate h t) :
    Core a b h t := by
  have w := (IslandNineBand.valid l p (W a b) g m).2.2.2.2.1
  have e : t = IslandNine.x (t/256) := by
    have := p.2.1
    unfold IslandNine.x
    omega
  refine ⟨⟨p,w⟩,p.1,w,m,t/256,e,?_⟩
  generalize t/256 = k at *
  subst t
  obtain ⟨u,r,f,v⟩ := IslandEight.first k
  exact ⟨u,r,f,v,IslandNine.equiv k⟩

theorem source {a b : ℕ} (l : 4*b < a) : ¬Summable (rate (Core a b)) := by
  intro s
  apply GuardArmRange.band _ (IslandNineBand.cut (W a b) (ActiveJoin.paid l))
  apply (summable_nat_add_iff 8).mp
  apply Summable.of_nonneg_of_le (fun i => by unfold rate; positivity) _
    ((summable_nat_add_iff 8).mpr s)
  intro i
  unfold rate
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  unfold PrimitiveRoots.tally
  apply HubVariance.mono
  intro t _
  by_cases p : (IslandNineMass.P (i+8) t ∧
      W a b (i+8) < AdjacentSmall.gap (2*t) (i+8+1)) ∧ GuardArmRange.Moderate (i+8) t
  · have v := package (by omega : 8 ≤ i+8) p.1.1 p.1.2 p.2
    simp [WordCover.bit,p,v]
  · simp [WordCover.bit,p]

theorem control {a b : ℕ} (l : 4*b < a)
    (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (room : ∀ h, M h ≤ 2^(h/4)) :
    ¬Summable (rate (Full (Core a b) M Z)) :=
  GuardArmFilter.transfer _ (fun _ _ p => p.2.1) (source l) M Z room

theorem project {a b M Z h t} (p : Full (Core a b) M Z h t) :
    Full (GuardArmDelay.Base a b) M Z h t := by
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨c,u⟩,v⟩,w⟩,s⟩,x⟩,y⟩,z⟩,f⟩ := p
  exact ⟨⟨⟨⟨⟨⟨⟨⟨c.1,u⟩,v⟩,w⟩,s⟩,x⟩,y⟩,z⟩,f⟩

theorem pattern {a b M Z h t} (p : Full (Core a b) M Z h t) :
    IslandEightPower.Pattern a b h t :=
  p.1.1.1.1.1.1.1.1.2

theorem clock {a b M Z h t i} (p : Full (Core a b) M Z h t)
    (e : run (2*t+1) i = 1) :
    2*(h+1)+3*(odds (2*t) (h+1)+W a b h+1) ≤ 2*i :=
  GuardArmDelay.clock (project p) e

open Lean in
run_cmd do
  for (n,deps) in #[
      (`EightControl.package, #[`IslandNineBand.valid, `IslandEight.first, `IslandNine.equiv]),
      (`EightControl.source, #[`ActiveJoin.paid, `IslandNineBand.cut, `GuardArmRange.band,
        `EightControl.package]),
      (`EightControl.control, #[`GuardArmFilter.transfer, `EightControl.source]),
      (`EightControl.project, #[`EightControl.Core]),
      (`EightControl.pattern, #[`IslandEightPower.Pattern]),
      (`EightControl.clock, #[`GuardArmDelay.clock, `EightControl.project])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end EightControl
