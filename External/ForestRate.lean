import GuardWalkProb
import StripLaw

namespace ForestRate
open ActiveWalk GuardWalkProb Classical

theorem uniform : ∃ C : ℕ, ∀ m u A : ℕ, ∀ s : ActiveWalk.S,
    GuardRankReal.small m s → 1≤u → m≤u^2 → s.1≤u → 1≤A →
    (A:ℝ)*tree live (steps (C*A) u m) s ≤ 1/2 := by
  obtain ⟨D⟩ := existsBudget
  obtain ⟨C,c⟩ := exists_nat_gt (58*(153+D.B))
  refine ⟨C,fun m u A s v p a b g => ?_⟩
  have l : 1≤C := by exact_mod_cast (show (1:ℝ)≤C by linarith [D.pos])
  have h : 1≤C*A*u := Nat.mul_pos (Nat.mul_pos l g) p
  have t := GuardWalkBurn.burn D h (Nat.cast_nonneg (α:=ℝ) u) (50*m) s
  have q : (level s)^2≤(u:ℝ)^2 := by
    unfold level;exact_mod_cast Nat.pow_le_pow_left b 2
  have r : (m:ℝ)≤(u:ℝ)^2 := by exact_mod_cast a
  have e : (1:ℝ)≤u := by exact_mod_cast p
  have f : (u:ℝ)*(101+D.B)≤(u:ℝ)^2*(101+D.B) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by linarith [D.pos])
  have j := mul_le_mul_of_nonneg_left (cool v) (Nat.cast_nonneg (α:=ℝ) u)
  have y := mul_le_mul_of_nonneg_left c.le (sq_nonneg (u:ℝ))
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<u*(C*u:ℕ) by
    exact_mod_cast Nat.mul_pos p (Nat.mul_pos l p))
  unfold steps
  push_cast at t ⊢
  linarith only [t,f,q,r,j,y]

theorem rate : ∃ C : ℕ, ∀ h x A : ℕ, 2^128≤h → x∈DepthPool.pool h → 1≤A →
    let m := GuardRankNoise.size (StripNoise.radius h+1) (h+1)
    (A:ℝ)*StripLaw.portion h x (steps (C*A) m m) ≤ 1/2 := by
  obtain ⟨C,f⟩ := uniform
  refine ⟨C,fun h x A l e g => ?_⟩
  intro m
  obtain ⟨b,k⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp e).1).1
  obtain ⟨s,p,q⟩ := GuardRankNormal.pair l k
  have u : x<2^(h+1) := by rw [pow_succ']; exact Finset.mem_range.mp b
  have z : 1≤m := by unfold m GuardRankNoise.size; omega
  rw [StripLaw.exactPortion u p]
  exact f m m A s q z (by simpa using Nat.pow_le_pow_right z (by decide : 1≤2)) q.1 g

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestRate.uniform, #[`GuardWalkBurn.burn, `GuardWalkProb.cool]),
      (`ForestRate.rate, #[`ForestRate.uniform, `GuardRankNormal.pair, `StripLaw.exactPortion])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestRate
