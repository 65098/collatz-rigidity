import IslandEscape
import GuardRunStack

namespace IslandFilter
open GuardRunIsland GuardRunStack PrimitiveRoots OrbitBirth IslandEscape

def keep (P : ℕ → ℕ → Prop) (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (h t : ℕ) : Prop :=
  ((P h t ∧ free M Z h (2*t-1)) ∧ free M Z h (2*t)) ∧ free M Z h (2*t+1)

theorem balance (P : ℕ → ℕ → Prop) (p : ∀ h t, P h t → 2^h ≤ t)
    (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (h : ℕ) (room : M h ≤ 2^(h/4)) :
    tally (P h) (2*2^h) ≤ 6*2^(h/2) + tally (keep P M Z h) (2*2^h) := by
  have pos (t : ℕ) (e : P h t) : 0 < t := (Nat.two_pow_pos h).trans_le (p h t e)
  have a := pull M Z h room (fun t => 2*t-1) (by rw [pow_succ]; dsimp only; intros; omega)
    (by dsimp only; intros; omega) (P h) pos
  have b := pull M Z h room (fun t => 2*t) (by rw [pow_succ]; dsimp only; intros; omega)
    (by dsimp only; intros; omega) (fun t => P h t ∧ free M Z h (2*t-1))
    (fun t e => pos t e.1)
  have c := pull M Z h room (fun t => 2*t+1) (by rw [pow_succ]; dsimp only; intros; omega)
    (by dsimp only; intros; omega) (fun t => (P h t ∧ free M Z h (2*t-1)) ∧ free M Z h (2*t))
    (fun t e => pos t e.1.1)
  have f := Nat.pow_le_pow_right (by decide : 0<2) (by omega : (h+1)/2 ≤ h/2+1)
  rw [pow_succ] at f
  unfold keep
  dsimp only at a b c
  omega

/-- The set may already carry other restrictions. Each of the three
additional tests costs at most a summable fraction of the shell. -/
theorem triple (P : ℕ → ℕ → Prop) (p : ∀ h t, P h t → 2^h ≤ t)
    (d : ¬Summable (rate P)) (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ)
    (room : ∀ h, M h ≤ 2^(h/4)) : ¬Summable (rate (keep P M Z)) := by
  intro s
  apply d
  have g := summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤3/4) (by norm_num)
  apply Summable.of_nonneg_of_le (fun h => by unfold rate; positivity) _ ((g.mul_left 6).add s)
  intro h
  have u : (tally (P h) (2*2^h) : ℝ) ≤ 6*2^(h/2) + (tally (keep P M Z h) (2*2^h) : ℝ) := by
    exact_mod_cast balance P p M Z h (room h)
  apply le_trans (div_le_div_of_nonneg_right u (by positivity))
  rw [add_div,mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (GuardRunSeries.geom h) (by norm_num)) le_rfl

theorem wide (P : ℕ → ℕ → Prop) (p : ∀ h t, P h t → 2^h ≤ t ∧ Island t)
    (d : ¬Summable (rate P)) (R : ℕ → ℕ) (s : Summable (activeRate R)) :
    ¬Summable (rate (fun h t => P h t ∧ IslandGap.Wide (R h) h t)) := by
  intro hs
  apply d
  apply Summable.of_nonneg_of_le (fun h => by unfold rate; positivity) _ (hs.add (s.mul_left 2))
  intro h
  have u : (tally (P h) (2*2^h) : ℝ) ≤
      (tally (fun t => P h t ∧ IslandGap.Wide (R h) h t) (2*2^h) : ℝ) +
      (tally (AdjacentSmall.active (R h) (h+1)) (2^(h+1)) : ℝ) := by
    exact_mod_cast IslandGap.split (R h) h (P h) (p h)
  apply le_trans (div_le_div_of_nonneg_right u (by positivity))
  simp only [rate,activeRate,add_div,pow_succ (2:ℝ)]
  field_simp
  linarith

theorem together (P : ℕ → ℕ → Prop) (p : ∀ h t, P h t → 2^h ≤ t ∧ Island t)
    (d : ¬Summable (rate P)) (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ)
    (room : ∀ h, M h ≤ 2^(h/4)) (R : ℕ → ℕ) (s : Summable (activeRate R)) :
    ¬Summable (rate (fun h t => keep P M Z h t ∧ IslandGap.Wide (R h) h t)) :=
  wide _ (fun h t e => p h t e.1.1.1)
    (triple P (fun h t e => (p h t e).1) d M Z room) R s

open Lean in
run_cmd do
  for (n,deps) in #[
      (`IslandFilter.balance, #[`GuardRunIsland.pull]),
      (`IslandFilter.triple, #[`IslandFilter.balance, `GuardRunSeries.geom]),
      (`IslandFilter.wide, #[`IslandGap.split]),
      (`IslandFilter.together, #[`IslandFilter.triple, `IslandFilter.wide])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end IslandFilter
