import GuardDualOrder

namespace ForestCoreSlope
open GuardDualTable ForestGateFamily ForestGateUniversal FloorVisits Clock24 CrossScale
open Finset Classical
variable {n : ℕ}

theorem l (a : 2^128≤n) (x z t s h : ℕ)
    (u : Landing (2^height n) x z t) (v : odds x t=s) (lo : 2^h≤x)
    (hi : x<2^(h+1)) (time : t≤6*h) (b : InBlock h n) :
    2^height n*2^t ≤ 8*(3^s*2^h) ∧ 3^s*2^h ≤ 2^t*2^height n := by
  obtain ⟨r,w⟩ := GuardPackSpace.line u v
  refine ⟨?_,(Nat.mul_le_mul_left _ lo).trans (r.trans (Nat.mul_le_mul_left _ u.2.1))⟩
  obtain ⟨_,_,e,k,_,c,_⟩ := IslandPortGateLists.scale a b
  have d := b.1
  have f : 0<h := by omega
  have tp : 0<t := by
    by_contra! q
    have m := u.1.trans_le u.2.1
    rw [Nat.eq_zero_of_le_zero q, run] at m
    exact (Nat.pow_lt_pow_right (by decide : 1<2) (show height n<h by omega)).not_ge (lo.trans m)
  have y := IslandPortGateDest.highSide u tp
  have shape := IslandPortGateNormal.shape (show 20≤n by omega)
  have g : 4*s≤2^height n := by
    have p := ForestGateFiber.oddCount x t
    have t1 := Nat.pow_le_pow_right (by decide : 0<2)
      (show IslandPortDigitAfter.clock h + 5 ≤ height n by omega)
    rw [pow_add] at t1
    omega
  have hi' := Nat.mul_le_mul_left (3^s) hi.le
  rw [pow_succ,← mul_assoc] at hi'
  have g' := Nat.mul_le_mul_left (2^t) g
  have y' := Nat.mul_le_mul_left (2^t) y.le
  linarith only [hi',g',y',w]

theorem left (a : 2^128≤n) {D : Data n} (d : Ok D) (j : Fin (n+1)) :
    2^height n*2^D.m j ≤ 8*(3^o D j*2^D.h j) ∧ 3^o D j*2^D.h j ≤ 2^D.m j*2^height n := by
  obtain ⟨b,s,u,_,t,_⟩ := d.2 j
  have r := StripGateDual.edgeOf (mem_filter.mp s).1
  exact l a _ _ _ _ _ u rfl (mem_filter.mp r).2.1 (by rw [pow_succ'];exact mem_range.mp (mem_filter.mp r).1) t b

theorem right (a : 2^128≤n) {D : Data n} (d : Ok D) (j : Fin (n+1)) :
    2^height n*2^D.t j ≤ 8*(3^p D j*2^D.h j) ∧ 3^p D j*2^D.h j ≤ 2^D.t j*2^height n := by
  obtain ⟨b,s,_,u,_,t,_⟩ := d.2 j
  have r := StripGateDual.edgeOf (mem_filter.mp s).1
  exact l a _ _ _ _ _ u rfl (Nat.le_succ_of_le (mem_filter.mp r).2.1)
    (StripGateDual.room (mem_filter.mp s).1) t b

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestCoreSlope.l, #[`GuardPackSpace.line,`IslandPortGateLists.scale,
        `IslandPortGateDest.highSide,`ForestGateFiber.oddCount,`IslandPortGateNormal.shape]),
      (`ForestCoreSlope.left, #[`ForestCoreSlope.l,`StripGateDual.edgeOf]),
      (`ForestCoreSlope.right, #[`ForestCoreSlope.l,`StripGateDual.room])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestCoreSlope
