import LockCover
import PrefixMass
import IslandPortLock
import FinalGoal

namespace LockGoal
open GateTest Filter SourceDensity LockBudget PrefixMass Classical
open CrossScale Clock24 IslandPortPhase GuardRunStack StripClockCost
noncomputable section

def core (h : ℕ) := (pool h).filter (Rich (pool h) (h+1))

theorem affine {S : Finset ℕ} {i j D : ℕ}
    (u : ∀ x∈S, ∀ y∈S, odds x i = odds y i ∧ odds (x+1) j = odds (y+1) j ∧
      (run (y+1) j:ℝ)-run (x+1) j =
        factor D x i j*((run y i:ℝ)-run x i)) :
    Locks S (min i j) (max i j) := by
  intro x a y b r
  obtain ⟨l,m,n⟩ := u x a y b
  exact IslandPortLock.lock l m n r

def Cheap (h : ℕ) (b : ℝ) : Prop :=
  ∃ (A : Finset ℕ) (C : ℕ → Finset ℕ) (L : ℕ → ℕ) (w : ℕ → ℝ),
    (∀ a∈A, 0≤w a) ∧
    (∀ x∈core h, 1≤∑ a∈A, if x∈C a then w a else 0) ∧
    (∀ a∈A, C a ⊆ Finset.range (2^(h+1))) ∧
    (∀ a∈A, Chain (C a) (h+1) (L a)) ∧
    (∑ a∈A, w a / 2^(L a)) ≤ b

theorem transfer {h : ℕ} {b : ℝ} (c : Cheap h b) : rate keep h ≤ 4*b := by
  obtain ⟨A,C,L,w,u,v,t,z,f⟩ := c
  have e := (LockCover.bound A (core h) C L w u v t z).trans f
  have m : ((pool h).card:ℝ) ≤ 2*((core h).card:ℝ) := by
    exact_mod_cast (show (pool h).card ≤ 2*(core h).card from unrestricted (pool h) (h+1))
  rw [SourceDensity.size,div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity),pow_succ] at e
  linarith

theorem sufficient {b : ℕ → ℝ} (s : Summable b) (q : ∀ᶠ h in atTop, Cheap h (b h)) :
    CollatzGoal.FinalBound := by
  apply CollatzGoal.criterion.mp
  intro x p
  by_contra n
  apply TurnSeries.not_summable ⟨x,p,n⟩
  apply Summable.of_nonneg_of_le (fun _ => by unfold LeakSeries.term; positivity)
    StripClockCost.partition (lossPaid.add ?_)
  apply Summable.of_norm_bounded_eventually (s.mul_left 4)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [q] with h v
  rw [Real.norm_of_nonneg (by unfold rate; positivity)]
  exact transfer v

end

open Lean in
run_cmd do
  for (n,deps) in #[
      (`LockGoal.affine, #[`IslandPortLock.lock]),
      (`LockGoal.transfer, #[`LockCover.bound, `PrefixMass.unrestricted, `SourceDensity.size]),
      (`LockGoal.sufficient, #[`LockGoal.transfer, `CollatzGoal.criterion,
        `TurnSeries.not_summable, `StripClockCost.partition, `StripClockCost.lossPaid])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end LockGoal
