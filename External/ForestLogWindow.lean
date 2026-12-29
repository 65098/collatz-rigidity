import ForestLogCost
import ForestLogRatio
namespace ForestLogWindow
open GuardDualFuture ForestGateFamily GuardDualTable StripPoolAfter StripPoolClock
open StripNearTest StripPreSpan StripPoolCharge FloorVisits CrossScale Clock24 Finset
open GuardLinkTopWindow ForestLateList StripFuzzySpan StripPoolSample
noncomputable section
variable {n x y z v t u r s p q l m a b : ℕ}
open StripPoolLoss StripPoolShield StripPoolPhase StripPoolLong Classical

open ForestLogCost
def slot (n x t : ℕ) := ⌊4*(GuardLinkTopWindow.K n:ℝ)*loss x t⌋₊

theorem side (L : Landing (2^height n) x z t) (R : Landing (2^height n) y v u)
    (X : 0<z) (Y : 0<v) (hx : 0<x) (hy : 0<y) (w : slot n x t=slot n y u)
    (h : shiftedClose n x y p q l m) :
    GuardLinkTopWindow.K n*(3^(p+odds y u)*(2^(t+l)*z)) ≤
      (GuardLinkTopWindow.K n+1)*(3^(q+odds x t)*(2^(u+m)*v)) := by
  let k : ℝ := GuardLinkTopWindow.K n
  let C : ℝ := 3^odds x t*3^odds y u
  have kp : 1≤k := by
    unfold k
    exact_mod_cast (Nat.two_pow_pos _ : 1≤GuardLinkTopWindow.K n)
  have g : 4*k*(3^p*(2^l*(x:ℝ))) ≤ (4*k+1)*(3^q*(2^m*(y:ℝ))) := by
    unfold k;exact_mod_cast h.1
  have d : 4*k*loss x t ≤ 4*k*loss y u+1 := by
    have e := Nat.lt_floor_add_one (4*k*loss x t)
    change ⌊4*k*loss x t⌋₊=⌊4*k*loss y u⌋₊ at w
    rw [w] at e
    have := (ForestLogCost.bound (t:=u) hy).1
    exact e.le.trans (add_le_add_left (Nat.floor_le (by positivity)) _)
  have r : k*(3^(p+odds y u)*(2^(t+l)*(z:ℝ))) ≤
      (k+1)*(3^(q+odds x t)*(2^(u+m)*(v:ℝ))) := by
    apply ForestLogRatio.transfer (X:=C*(3^p*(2^l*x))) (Y:=C*(3^q*(2^m*y))) kp
      (by positivity) (by positivity) (by unfold C;positivity) (by unfold C;positivity)
    · rw [mul_left_comm,mul_left_comm (4*k+1)]
      exact mul_le_mul_of_nonneg_left g (by unfold C;positivity)
    unfold ForestLogCost.loss at d
    rw [L.1,R.1] at d
    convert d using 3 <;> unfold C <;> simp only [pow_add] <;> field_simp
  unfold k at r
  exact_mod_cast r

theorem separated (S : Shield n z v)
    (L : Landing (2^height n) x z t) (R : Landing (2^height n) y v u)
    (X : 0<z) (Y : 0<v) (a0 : p+odds y u ≤ q+odds x t+depth n)
    (b0 : q+odds x t ≤ p+odds y u+depth n)
    (hx : 0<x) (hy : 0<y) (h : shiftedClose n x y p q l m) :
    slot n x t≠slot n y u := by
  intro w
  have g := side L R X Y hx hy w h
  have h' : shiftedClose n y x q p m l := ⟨h.2,h.1⟩
  have k := side R L Y X hy hx w.symm h'
  let d := min (p+odds y u) (q+odds x t)
  have c : Landing (2^height n) z z 0 := ⟨rfl,L.2.1,by intro i h;omega⟩
  have b : Landing (2^height n) v v 0 := ⟨rfl,R.2.1,by intro i h;omega⟩
  apply S.2 z 0 v 0 c b (Nat.zero_le _) (Nat.zero_le _)
    (p+odds y u-d) (by unfold d;omega) (q+odds x t-d) (by unfold d;omega) (t+l) (u+m)
  apply StripPoolScale.cancel (by positivity : 0<3^d)
  rw [←mul_assoc,←mul_assoc (3^d) (3^(q+odds x t-d)),←pow_add,←pow_add,
    Nat.add_sub_of_le (min_le_left ..),Nat.add_sub_of_le (min_le_right ..)]
  exact ⟨g,k⟩


end

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestLogWindow.side, #[`ForestLogCost.bound,`ForestLogRatio.transfer,`Nat.floor_le]),
      (`ForestLogWindow.separated, #[`ForestLogWindow.side,`StripPoolScale.cancel])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext,`Classical.choice,`Quot.sound].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestLogWindow
