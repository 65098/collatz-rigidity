import GapCount
import SafeSources
import StripLockGap
import FinalGoal

namespace SkewDiversity
open GateTest IslandRestart IslandPortShear SafeSources Filter Classical
noncomputable section

def Values (h : ℕ) (Y : Finset ℝ) :=
  ∀ x ∈ pool h, ∀ i j, First (h/8) x i → First (h/8) (x+1) j →
    skew x (h/8) i j ∈ Y

theorem lower {h : ℕ} (l : 2^128≤h) {Y : Finset ℝ} (v : Values h Y) :
    (pool h).card * 2^(StripSigned.K (h/8)) ≤ Y.card * 2^h := by
  have w (x : ℕ) : ∃ i j : ℕ, x∈pool h →
      First (h/8) x i ∧ First (h/8) (x+1) j ∧ max i j ≤ h+1 ∧
        StripSigned.K (h/8)+1 ≤ max i j-min i j := by
    by_cases t : x∈pool h
    · obtain ⟨m,p⟩ := Finset.mem_filter.mp t
      have e : ¬StripLockGap.exception (ActiveWalk.window 5 1) h x :=
        fun a => a.elim p.1 p.2
      obtain ⟨i,j,a,b,c,_,f⟩ := StripLockGap.bound l (Finset.mem_filter.mp m).2 e
      exact ⟨i,j,fun _ => ⟨a,b,by omega,f⟩⟩
    exact ⟨0,0,fun a => (t a).elim⟩
  choose I J f using w
  have s : pool h ⊆ Finset.range (2^(h+1)) := by
    rw [pow_succ']
    intro x t
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp t).1).1
  have a := GapCount.bound s f
  have b : (pool h).image (fun x => skew x (h/8) (I x) (J x)) ⊆ Y := by
    intro y t
    obtain ⟨x,m,rfl⟩ := Finset.mem_image.mp t
    exact v x m _ _ (f x m).1 (f x m).2.1
  have g := a.trans (Nat.mul_le_mul_right _ (Finset.card_le_card b))
  rw [pow_succ,pow_succ,← mul_assoc,← mul_assoc] at g
  exact Nat.le_of_mul_le_mul_right g (by decide : 0 < 2)

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ᶠ h : ℕ in atTop, ∀ Y : Finset ℝ, Values h Y →
      2^(StripSigned.K (h/8)) < (h+1)^2*Y.card := by
  apply ((SafeSources.often bad).and_eventually (eventually_ge_atTop (2^128))).mono
  rintro h ⟨d,l⟩ Y v
  apply Nat.lt_of_mul_lt_mul_right (a:=2^h)
  have u := (Nat.mul_lt_mul_of_pos_right d (Nat.two_pow_pos (StripSigned.K (h/8))))
  rw [mul_comm (2^h),mul_assoc] at u
  exact u.trans_le (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (lower l v))

theorem sufficient (c : ∀ᶠ h : ℕ in atTop, ∃ Y : Finset ℝ, Values h Y ∧
    (h+1)^2*Y.card ≤ 2^(StripSigned.K (h/8))) : CollatzGoal.FinalBound := by
  apply CollatzGoal.criterion.mp
  intro x p
  by_contra n
  obtain ⟨h,f,Y,v,q⟩ := ((forced ⟨x,p,n⟩).and_eventually c).exists
  exact (f Y v).not_ge q

end
open Lean in
run_cmd do
  for (n,deps) in #[
      (`SkewDiversity.lower, #[`GapCount.bound, `StripLockGap.bound, `Finset.card_le_card]),
      (`SkewDiversity.forced, #[`SafeSources.often, `SkewDiversity.lower]),
      (`SkewDiversity.sufficient, #[`CollatzGoal.criterion, `SkewDiversity.forced])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end SkewDiversity
