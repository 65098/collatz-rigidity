import ForestSharpLoss
import ForestStablePack
import ForestSharpRate
namespace ForestSharpFiber
open ForestGateFamily StripPreSpan Finset Classical GuardDualTable GuardDualSlope
open IslandPortRatioDirectPack IslandPortRatioFutureAvoid Clock24 CrossScale OddCharge
variable {n t : ℕ} {D : ℕ → Data n}

theorem near {x y : ℕ} (a : 2^128≤n) (b : t≤height n)
    (r : IslandPortRatioFutureCost.Regular n y)
    (e : run x t=run y t) (q : odds x t=odds y t) :
    x≤y+t*2^((207519*t+2*height n)/1000000+1054) := by
  have l := ForestSharpLoss.bound a r b
  have g := ordered x t
  unfold loss top base at *
  rw [e,q] at g
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<3) (n:=odds y t))
  rw [mul_add]
  omega

theorem cap (a : 2^128≤n) (o : Pool D) (r : ∀ i<sizeN n,Stable (D i))
    (b : 200*t≤199*height n) {S : Finset ℕ} (s : S⊆range (sizeN n))
    (l : Fin (n+1)) (c : Bool)
    (e : ∀ i∈S,∀ j∈S,run (out (D i) l c) t=run (out (D j) l c) t)
    (q : ∀ i∈S,∀ j∈S,odds (out (D i) l c) (height n)=odds (out (D j) l c) (height n)) :
    S.card≤2^(201490*height n/1000000) := by
  have sub (i) (I : i∈S) := mem_range.mp (s I)
  have v : t≤height n := by omega
  have pack := ForestStablePack.pack (S:=S) (z:=fun i => out (D i) l c) (d:=tol n)
    (w:=t*2^((207519*t+2*height n)/1000000+1054))
  have h : (S.card-1)*(tol n+1)≤t*2^((207519*t+2*height n)/1000000+1054) := by
    apply pack
    · intro i I j J ne
      have u := o.2 i (sub i I) j (sub j J) ne l c l c
      unfold StripFuzzySpan.Around at u
      omega
    intro i I j J
    apply near a v (r j (sub j J) l c) (e i I j J)
    have w := q i I j J
    obtain ⟨m,H⟩ := Nat.exists_eq_add_of_le v
    rw [H,ChargeLanding.splitOdds,ChargeLanding.splitOdds,e i I j J] at w
    exact Nat.add_right_cancel w
  have f := Nat.lt_of_mul_lt_mul_right (h.trans_lt (ForestSharpRate.budget a b))
  omega

open Lean in
run_cmd do
  for (n, deps) in #[
      (`ForestSharpFiber.near, #[`ForestSharpLoss.bound, `OddCharge.ordered]),
      (`ForestSharpFiber.cap, #[`ForestSharpFiber.near, `ForestStablePack.pack,
        `ForestSharpRate.budget, `ChargeLanding.splitOdds])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestSharpFiber
