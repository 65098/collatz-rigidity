import StripPoolDense

namespace ForestHiddenBudget
open GuardLinkFan ForestGateFamily StripPoolDense StripPoolPolicy

theorem budget {n m v y : ℕ} (a : 2^128≤n) (b : m≤20) (h : v≤count n)
    (q : N n-1≤2*y) :
    m*2≤deg n ∧ v≤2^(47*height n/1000+1)*deg n ∧
    2^((969-48*m)*height n/1000)*2^(m*(47*height n/1000+1+1))<y := by
  have H : 100000≤height n := by
    have e := Nat.le_self_pow (by decide : 6≠0) (n+1)
    unfold height
    omega
  refine ⟨?_,?_,?_⟩
  · apply le_trans (by omega : m*2 ≤ 2^6)
    exact Nat.pow_le_pow_right (by decide) (by omega : 6 ≤ height n/200)
  · apply h.trans
    rw [count, deg, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  let e := (969-48*m)*height n/1000+m*(47*height n/1000+1+1)
  have z : e+2≤97*height n/100 := by
    have d := Nat.div_mul_le_self ((969-48*m)*height n) 1000
    have f := Nat.mul_le_mul_left m (Nat.div_mul_le_self (47*height n) 1000)
    have g := Nat.sub_add_cancel (show 48*m≤969 by omega)
    have j := congrArg (fun r : ℕ => r*height n) g
    have k := Nat.mod_lt (97*height n) (by decide : 0<100)
    have l := Nat.mod_add_div (97*height n) 100
    unfold e
    nlinarith only [d,f,j,k,l,H,b,Nat.zero_le (m*height n)]
  rw [← pow_add]
  change 2^e < y
  have r := Nat.pow_le_pow_right (by decide : 0<2) z
  rw [pow_add] at r
  unfold N at q
  have := Nat.two_pow_pos e
  omega

open Lean in
run_cmd do
  let n := `ForestHiddenBudget.budget
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`StripPoolDense.deg, `StripPoolPolicy.count, `GuardLinkFan.N, `Nat.pow_le_pow_right] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end ForestHiddenBudget
