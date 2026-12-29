import ForestLateSelect

namespace ForestLateSize
open ForestGateFamily ForestDualGate IslandPortDigitAfter ForestLateSelect
open GuardPackShape (width base)
variable {n : ℕ}

theorem margin (a : 2^128≤n) : 97*height n/100 + fee n ≤ bits n := by
  have gap := (IslandPortGateLists.scale a ForestDualRows.last).2.2.2.2.1
  have l : 1000000≤n := by omega
  have c : clock ((n+2)^6) ≤ 6*(n+2)+3 := by
    apply (Nat.log2_lt (by positivity : 7*(n+2)^6≠0)).mpr
    rw [pow_add,pow_mul']
    have z := Nat.pow_le_pow_left (Nat.lt_two_pow_self : n+2<2^(n+2)).le 6
    have := Nat.pow_pos (show 0<n+2 by omega) (n:=6)
    omega
  have g : fee n≤extra n/20 := by
    apply Nat.le_div_iff_mul_le (by decide : 0<20) |>.mpr
    apply Nat.le_div_iff_mul_le (by decide : 0<100) |>.mpr
    have z := Nat.pow_le_pow_left (show n+1≤n+2 by omega) 6
    have d : width n+(6*(n+2)+3)*7+8+((6*(n+2)+3)*10+8)*(n+1)≤
        (n+1)^6/2000 := by
      rw [Nat.le_div_iff_mul_le (by decide : 0<2000)]
      unfold width base
      have m : ((n+2)^6+(6*(n+2)+3)*7+8+((6*(n+2)+3)*10+8)*(n+1))*2000≤
          (n+1)^6*2001 := by
        clear a c z gap
        obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le l
        ring_nf
        omega
      linarith only [m,Nat.sub_add_cancel z]
    have w : fee n≤(n+1)^6/2000 := by
      unfold fee ForestLateTags.fee ForestBucketBudget.charge GuardDualStrip.extraFee GuardDualSync.fee
      have := Nat.mul_le_mul_right (n+1) c
      linarith only [d,c,this,Nat.mul_le_mul_right (n+1) gap]
    omega
  obtain ⟨p,q,_⟩ := IslandPortGateNormal.shape (n:=n) (by omega)
  unfold bits IslandPortGateNormal.lower
  omega

theorem rows {s : ℕ} (a : 2^128≤n) (h : 2^bits n < (s+1)*2^fee n) :
    2^(97*height n/100)≤s := by
  have u := (Nat.pow_le_pow_right (by decide : 0<2) (margin a)).trans_lt h
  rw [pow_add] at u
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right u)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestLateSize.margin, #[`IslandPortGateLists.scale,`IslandPortGateNormal.shape,`ForestLateSelect.fee]),
      (`ForestLateSize.rows, #[`ForestLateSize.margin,`Nat.pow_le_pow_right])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestLateSize
