import ForestOddShared
import ForestOddTranslateRoom

namespace ForestOddTranslate
open ForestGateFamily FloorVisits Clock24 CrossScale ForestOddTight
local notation "top" => IslandPortRatioRelayTop.top

private theorem lower {a t x z : ℕ} (A : Landing (2^a) x z (t+1)) : 2^(a-1)≤z := by
  have w := A.2.2 t (Nat.lt_succ_self t)
  rw [←A.1,run]
  unfold CrossScale.T
  cases a with
  | zero => norm_num at w ⊢; split <;> omega
  | succ a => rw [pow_succ] at w; simp only [Nat.succ_sub_one]; split <;> omega

theorem shift {n u p x y w v z Z : ℕ} (h : 2^128≤n) (T : u≤5*height n)
    (X : Landing (2^gate n) x z u) (Y : Landing (2^gate n) y z u)
    (W : Landing (2^gate n) w Z u) (V : Landing (2^gate n) v Z u)
    (e : odds x u=p) (f : odds y u=p) (g : odds w u=p) (k : odds v u=p)
    (a : x≤2^top n) (b : y≤2^top n) (c : w≤2^top n) (d : v≤2^top n)
    (m : x%2^(height n/3)=w%2^(height n/3)) (l : y%2^(height n/3)=v%2^(height n/3)) :
    x+v=y+w := by
  cases u with
  | zero =>
    have A : x=y := X.1.trans Y.1.symm
    have B : v=w := V.1.trans W.1.symm
    rw [A,B]
  | succ u =>
    have L := (ForestOddTight.room h).2.1
    have A := ForestTernaryStep.close L (lower X) Y X (f.trans e.symm) T a
    have B := ForestTernaryStep.close L (lower X) X Y (e.trans f.symm) T b
    have C := ForestTernaryStep.close L (lower W) V W (k.trans g.symm) T c
    have D := ForestTernaryStep.close L (lower W) W V (g.trans k.symm) T d
    by_contra ne
    apply ForestTernaryMod.separate ne _ _ (ForestOddTranslateRoom.room h)
    · rw [Nat.add_mod,Nat.add_mod y,m,l,add_comm]
    · omega
    · omega

open Lean in
run_cmd do
  let n := `ForestOddTranslate.shift
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestOddTranslateRoom.room,`ForestOddTight.room,`ForestTernaryStep.close,
      `ForestTernaryMod.separate,``lower] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestOddTranslate
