import ForestPhaseWideResult
namespace ForestWaitTail
open ForestGateFamily Clock24 CrossScale Finset ForestOddTight IslandPortRatioRelayTop

theorem weight (B : ℕ) :
    (∑ x∈range (2^B), 6^(B-odds x B)*5^odds x B) = (11:ℕ)^B := by
  induction B with
  | zero => simp [odds]
  | succ B ih =>
    rw [pow_succ 2,mul_two,sum_range_add,←sum_add_distrib,pow_succ 11,←ih,sum_mul]
    apply sum_congr rfl
    intro x _
    have w := DeepFork.shadow x 1 B
    simp only [mul_one] at w
    have h := ForestGateFiber.oddCount x B
    obtain ⟨k,e⟩ := (show Odd (3:ℕ) from ⟨1,rfl⟩).pow (n:=odds x B)
    rw [add_comm (2^B) x]; simp only [odds,w.1,w.2]
    have q : (run x B+3^odds x B)%2 = 1-run x B%2 := by omega
    rw [q]
    have sub : B+1-odds x B=B-odds x B+1 := by omega
    rcases show run x B%2=0 ∨ run x B%2=1 by omega with h0|h1
    · rw [h0,Nat.sub_zero,add_zero,sub,Nat.add_sub_add_right,pow_succ]; ring
    rw [h1,Nat.sub_self,add_zero,sub,Nat.add_sub_add_right,pow_succ]; ring

theorem rate {j o m : ℕ} (A : 4*(j/80+1+2*m)+2*o≤j) :
    11^j ≤ 2^(j-m)*(6^(j-o)*5^o) := by
  let t := j/80+1
  have c : 121^j≤120^j*2^t := by
    apply (Nat.pow_le_pow_iff_left (by decide : 80≠0)).mp
    rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,mul_comm j 80,pow_mul,pow_mul 120]
    apply (Nat.pow_le_pow_left (show 121^80≤120^80*2 by decide +kernel) j).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by unfold t;omega))
  let d := j-2*o
  have e : 5^d*2^(t+2*m)≤6^d := by
    have w : 4*(t+2*m)≤d := by unfold d t;omega
    have v := Nat.pow_le_pow_left (show 5^4*2≤6^4 by decide) (t+2*m)
    rw [mul_pow,←pow_mul,←pow_mul] at v
    have f := Nat.mul_le_mul_left (5^(d-4*(t+2*m))) v
    rw [←mul_assoc,←pow_add,Nat.sub_add_cancel w] at f
    apply f.trans
    apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 5≤6) _)).trans
    rw [←pow_add,Nat.sub_add_cancel w]
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  rw [←pow_mul,mul_comm j 2,pow_mul,show 11^2=121 by decide]
  apply c.trans
  calc
    _ = 2^(2*(j-m))*6^j*5^(2*o)*(5^d*2^(t+2*m)) := by
      rw [pow_add,show 120=2^2*6*5 by decide,mul_pow,mul_pow,←pow_mul]
      rw [show 2*j=2*(j-m)+2*m by omega,pow_add,show j=2*o+d from by unfold d;omega] 
      rw [pow_add 5];unfold t;rw [show j=2*o+d from by unfold d;omega];ring
    _ ≤ 2^(2*(j-m))*6^j*5^(2*o)*6^d := Nat.mul_le_mul_left _ e
    _ = _ := by
      rw [mul_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,mul_comm (j-m) 2,
        mul_comm o 2,show (j-o)*2=j+d by unfold d;omega,pow_add]
      ring

theorem tail {n j : ℕ} (a:2^128≤n) (J:j≤45*height n/100) :
    ((Finset.range (2^j)).filter fun x=> 2*odds x j+height n/25<j).card ≤ 2^(j-200*height n/1000000) := by
  have h := (StripPoolRates.room a).1
  let S := ((Finset.range (2^j)).filter fun x=> 2*odds x j+height n/25<j)
  let f := fun x => 6^(j-odds x j)*5^odds x j
  let m := 200*height n/1000000
  apply Nat.le_of_mul_le_mul_right _ (show 0<11^j by positivity)
  calc
    S.card*11^j = ∑ _x∈S,11^j := by simp
    _ ≤ ∑ x∈S,2^(j-m)*f x := by
      apply sum_le_sum
      intro x X
      have := (mem_filter.mp X).2
      exact rate (by unfold m;omega)
    _ ≤ 2^(j-m)*11^j := by
      rw [←mul_sum,←weight]
      exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (show S⊆range (2^j) from filter_subset ..))

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestWaitTail.weight, #[`DeepFork.shadow]),
      (`ForestWaitTail.rate, #[`Nat.pow_le_pow_left]),
      (`ForestWaitTail.tail, #[`ForestWaitTail.weight,`ForestWaitTail.rate])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestWaitTail
