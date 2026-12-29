import ForestPairBand

namespace ForestPairDirect
open ForestGateFamily FloorVisits Clock24 CrossScale ForestOddTight

theorem direct {n u p x y z w : ℕ} (T : u≤5*height n)
    (X : Landing (2^gate n) x z u) (Y : Landing (2^gate n) y w u)
    (E : odds x u=p) (F : odds y u=p)
    (P : x%2^(height n/3)=y%2^(height n/3)) (U : height n/3≤u) :
    ForestPairBand.Band n u p z w := by
  generalize hd : height n/3 = d at P U
  unfold ForestPairBand.Band
  rw [hd]
  let k := odds x d
  have K : odds y d=k := (ForestMixedPrefix.prefix P d le_rfl).1.symm
  obtain ⟨A,a⟩ := FloorVisits.label (r:=0) X U
  obtain ⟨B,b⟩ := FloorVisits.label (r:=0) Y U
  rw [E] at a
  change p+0=odds (run x d) (u-d)+(0+k) at a
  rw [F,K] at b
  have kp : k≤p := by omega
  have L := GuardPackSpace.line A (show odds (run x d) (u-d)=p-k by omega)
  have R := GuardPackSpace.line B (show odds (run y d) (u-d)=p-k by omega)
  refine ⟨_,?_,ForestPairMod.residue P (show odds x d=k from rfl) U kp⟩
  have lim : p≤5*height n := E ▸ (ForestGateFiber.oddCount x u).trans T
  apply lt_of_le_of_lt _ (Nat.mul_lt_mul_of_pos_left
    (show p-k<5*height n+1 by omega) (Nat.two_pow_pos (u-d)))
  unfold Nat.dist
  omega

open Lean in
run_cmd do
  let n := `ForestPairDirect.direct
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestMixedPrefix.prefix,`FloorVisits.label,`GuardPackSpace.line,
      `ForestPairMod.residue,`ForestGateFiber.oddCount] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end ForestPairDirect
