import ForestColdSteps
import ForestColdProduct
namespace ForestColdLimit
open GuardLinkJumpBox ForestPoolPairs GuardLinkQuietDen IslandPortRatioQuietChain
open StripTriStamp ForestGateFamily Finset Classical
noncomputable section
theorem limit {n : ℕ} (a : 2^128≤n) (P : Pair n) (i : Arm n)
    (J : ℕ → Arm n) (q : ℕ → ℤ) (m H : ℕ) (s : J 0=i)
    (w : ∀ t<m, 0<q t ∧ den P i (J (t+1))=den P i (J t)*q t) :
    H < (∏ t∈range m,branches n (q t)) *
      (H/((radix n:ℤ)*den P i (J m)).toNat+1) * 2^(height n/1000) := by
  have pos : 0<radix n := Nat.two_pow_pos _
  let D := fun t => den P i (J t)
  have base : D 0=1 := by simp [D,s,den]
  have h := ForestColdProduct.prod (n:=n) D q m (fun t => positive ..) base w
  have t := ForestColdSteps.count J (den P i) m (by
    intro x X
    rw [(w x X).2]
    exact le_mul_of_one_le_right (positive ..).le (w x X).1)
  have c : ((range m).filter fun x => D x<D (x+1)).card≤2*(n+1) := by
    simpa [D,Arm,IslandPortRatioRelay.Col,mul_comm] using t
  have r := ForestRatioScale.scale a (Nat.succ_le_succ c)
  rw [pow_succ] at r
  let N := ((radix n:ℤ)*D m).toNat
  have e : N=(D m).toNat*radix n := by
    unfold N;rw [Int.toNat_mul (by positivity) (positive ..).le,Int.toNat_natCast,mul_comm]
  have p : 0<N := by rw [e];exact Nat.mul_pos (by have g : 0<D m := positive ..;omega) pos
  have f := (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self (H/N))
  apply f.trans_le
  have B := (Nat.mul_le_mul_right (radix n) h)
  rw [mul_assoc] at B
  have C := Nat.mul_le_mul_left (H/N+1) (B.trans (Nat.mul_le_mul_left _ r))
  rw [←e] at C
  conv_rhs at C => rw [←mul_assoc,mul_comm (H/N+1)]
  exact C
end
open Lean in
run_cmd do
  let n := `ForestColdLimit.limit
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestColdSteps.count, `ForestColdProduct.prod, `ForestRatioScale.scale, `GuardLinkQuietDen.positive] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestColdLimit
