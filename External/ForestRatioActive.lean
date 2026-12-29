import ForestJumpSize
import ForestRatioChain
import ForestRatioCoprime
namespace ForestRatioActive
open Finset Classical ForestGateFamily ForestPoolPairs ForestHiddenPrefix StripPoolSample StripPoolBlind
open GuardLinkJumpNetwork GuardLinkJumpBox GuardLinkPoolPhase GuardLinkQuietDen
open GuardLinkQuietActive GuardLinkQuietGrid IslandPortRatioFineJoint
open IslandPortRatioPalette IslandPortRatioPoolWord StripTriStamp ForestRatioChain
noncomputable section
variable {n a k : ℕ} {f : ℕ → Sample n} {r : ℕ → ℕ → ℕ} {E W A B : Finset ℕ}
  {i : Arm n}

def modulus (P : Pair n) (i j : Arm n) := (den P i j).toNat
inductive Cost (P : Pair n) (i : Arm n) (H : ℕ) : ℕ → ℕ → Prop
  | last (v : ℕ) : Cost P i H v (H/(radix n*v)+1)
  | more {v K : ℕ} (j : Arm n) (h : v∣modulus P i j) (t : Cost P i H (modulus P i j) K) :
      Cost P i H v (branches (radix n) v (modulus P i j)*K)

theorem count (p : ∀ m∈E,real (F f m)) (g : ∀ z∈W, RowsAt f z E (r z))
    (key : ∀ m∈E,∀ q∈E,key (F f m)=key (F f q)) (M : a∈E)
    (u : A⊆W) (v : B⊆W) (G : Grid f r E A B) (h : Hot f r E A B i)
    (c : Complex f E W k) {K : ℕ} (t : Cost (F f a) i (2^(height n-k)) 1 K) :
    A.card≤K := by
  obtain ⟨_,_,y,Y,_⟩ := id h
  let P := F f a
  let X := fun j x => V f r a j x - V f r a j y
  have div (j : Arm n) (x) (s : x∈A) : (radix n:ℤ) ∣ X j x := by
    have H := congrArg Prod.snd ((info (p a M) ((g y (v Y)).1 a M).1 j.1).2.trans
      (info (p a M) ((g x (u s)).1 a M).1 j.1).2.symm)
    have q : Nat.ModEq (radix n) (value P j.1 j.2 (r y a)) (value P j.1 j.2 (r x a)) := by
      rcases j with ⟨z,b⟩
      cases b
      · exact congrArg (fun z : Tag => z.2.2.1) H
      exact congrArg (fun z : Tag => z.2.2.2) H
    exact Nat.modEq_iff_dvd.mp q
  have build {l N : ℕ} (e : Cost P i (2^(height n-k)) l N) :
      ForestRatioChain.Chain A (X i) (radix n) (2^(height n-k)) l N := by
    induction e with
    | last => exact .stop _
    | more j d _ ih =>
      have z : (modulus P i j:ℤ)=den P i j := Int.toNat_of_nonneg (positive P i j).le
      refine .step (den P j i) (X j) (by have := positive P i j; omega) d ?_ (div j) ?_ ih
      · rw [z];exact ForestRatioCoprime.cop P i j
      intro x s
      rw [z]
      have H := small p (g x (u s)) (g y (v Y)) key M (every p g u v G s Y h) j
      rw [GuardLinkQuietDen.delta] at H
      exact H
  apply ForestRatioChain.total (build t) (Nat.two_pow_pos _) (div i)
  intro x s z b ne
  have H := ForestJumpSize.bound c g M (u s) (u b) ne i.1 i.2
  unfold X
  simp only [ne_eq,sub_left_inj,sub_sub_sub_cancel_right]
  exact ⟨sub_ne_zero.mp H.1,by push_cast;exact H.2⟩
end
open Lean in
run_cmd do
  let n := `ForestRatioActive.count
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestRatioChain.total, `ForestRatioCoprime.cop, `ForestJumpSize.bound,
      `GuardLinkQuietActive.every, `GuardLinkQuietDen.small, `IslandPortRatioPoolWord.info] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestRatioActive
