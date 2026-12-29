import ForestJumpDiv
import ForestJumpSize
namespace ForestJumpMixed
open GuardLinkJump GuardLinkJumpSafe GuardLinkJumpBatch GuardLinkJumpGrid GuardLinkJumpBox
open ForestPoolPairs IslandPortRatioPoolWord StripTriStamp GuardLinkPoolPhase
open ForestGateFamily StripPoolBlind StripPoolSample ForestHiddenPrefix IslandPortRatioFineJoint
open Finset Classical
noncomputable section
variable {n O T w d : ℕ} {P Q : Pair n} {x y X Y : ℕ}
def fee (P : Pair n) (i j l : Arm n) :=
  radix n * 2^(timeN P j-timeN P i) * 3^(oddN P i-oddN P l)
theorem multiple (p : real P) (s : x∈rows P) (t : y∈rows P)
    (a : rule P Q x y X Y d) (u : 3*w≤d) {i j l : Arm n}
    (h : Box P O T w i) (g : Box P O T w j) (f : Box P O T w l)
    (b : changeAt P Q x y X Y i.1 i.2) (c : changeAt P Q x y X Y j.1 j.2)
    (e : changeAt P Q x y X Y l.1 l.2) :
    (fee P i j l:ℤ) ∣ (slot P x y i.1 i.2).Y := by
  have R : 0<radix n := Nat.two_pow_pos _
  have r (z : Arm n) : (radix n:ℤ) ∣ (slot P x y z.1 z.2).Y := by
    have H := congrArg Prod.snd ((info p t z.1).2.trans (info p s z.1).2.symm)
    have q : Nat.ModEq (radix n) (value P z.1 z.2 y) (value P z.1 z.2 x) := by
      rcases z with ⟨v,b0⟩
      cases b0
      · exact congrArg (fun v : Tag => v.2.2.1) H
      exact congrArg (fun v : Tag => v.2.2.2) H
    exact Nat.modEq_iff_dvd.mp q
  have L := ForestJumpDiv.two R (r i) (r j) ((test a u h g b).mp c)
  have M := ForestJumpDiv.three R (r i) (r l) ((test a u h f b).mp e)
  rw [show (T+w-timeN P i)-(T+w-timeN P j)=timeN P j-timeN P i by unfold Box at *;omega] at L
  rw [show (oddN P i-O)-(oddN P l-O)=oddN P i-oddN P l by unfold Box at *;omega] at M
  unfold fee
  push_cast
  exact ForestJumpDiv.combine R L M
end
open Lean in
run_cmd do
  let n := `ForestJumpMixed.multiple
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestJumpDiv.two, `ForestJumpDiv.three, `ForestJumpDiv.combine,
      `IslandPortRatioPoolWord.info, ``test, `Nat.modEq_iff_dvd] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestJumpMixed
