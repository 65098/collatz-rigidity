import ForestBucketBudget

namespace ForestLateBudget
open GuardDualSync ForestGateFamily ForestDualGate IslandPortDigitAfter
open GuardPackShape (width base)
open GuardDualStrip (extraFee)
open ForestBucketBudget (charge)
variable {n : ℕ}

def K (n : ℕ) := 2^(51*height n/100)
def T (n : ℕ) := 2^(48*height n/100)
def R (n : ℕ) := 2^(height n-51*height n/100)

theorem start (a : 2^128≤n) : 2*(K n*T n)≤2^height n := by
  obtain ⟨p,q,_⟩ := IslandPortGateNormal.shape (n:=n) (by omega)
  rw [K,T,← pow_add,← pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem budget (a : 2^128≤n) :
    ((n+1)^2*((2*T n+1)*7*(3*R n+1)))*2^(charge n+1) ≤ 2^bits n := by
  have l : 1000000≤n := by omega
  have c : clock ((n+2)^6) ≤ 6*(n+2)+3 := by
    apply (Nat.log2_lt (by positivity : 7*(n+2)^6≠0)).mpr
    rw [pow_add,pow_mul']
    have z := Nat.pow_le_pow_left (Nat.lt_two_pow_self : n+2<2^(n+2)).le 6
    have := Nat.pow_pos (show 0<n+2 by omega) (n:=6)
    omega
  have g : charge n+2*(n+1)+20≤extra n/20 := by
    apply Nat.le_div_iff_mul_le (by decide : 0<20) |>.mpr
    apply Nat.le_div_iff_mul_le (by decide : 0<100) |>.mpr
    have z := Nat.pow_le_pow_left (show n+1≤n+2 by omega) 6
    have d : width n+(6*(n+2)+3)*7+6+((6*(n+2)+3)*8+4)*(n+1)+2*(n+1)+20≤
        (n+1)^6/2000 := by
      rw [Nat.le_div_iff_mul_le (by decide : 0<2000)]
      unfold width base
      have m : ((n+2)^6+(6*(n+2)+3)*7+6+((6*(n+2)+3)*8+4)*(n+1)+2*(n+1)+20)*2000≤
          (n+1)^6*2001 := by
        clear a c z
        obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le l
        ring_nf
        omega
      linarith only [m,Nat.sub_add_cancel z]
    have w : charge n+2*(n+1)+20≤(n+1)^6/2000 := by
      unfold charge extraFee fee
      have := Nat.mul_le_mul_right (n+1) c
      linarith only [d,c,this]
    omega
  obtain ⟨p,q,_⟩ := IslandPortGateNormal.shape (n:=n) (by omega)
  have y : (2*T n+1)*7≤2^(48*height n/100+5) := by
    unfold T
    rw [pow_add]
    have := Nat.two_pow_pos (48*height n/100)
    omega
  have b : 3*R n+1≤2^(height n-51*height n/100+2) := by
    unfold R
    rw [pow_add]
    have := Nat.two_pow_pos (height n-51*height n/100)
    omega
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.pow_le_pow_left (Nat.lt_two_pow_self : n+1<2^(n+1)).le 2)
    (Nat.mul_le_mul y b))).trans
  rw [← pow_mul,← pow_add,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold bits IslandPortGateNormal.lower
  omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestLateBudget.start, #[`IslandPortGateNormal.shape, `Nat.pow_le_pow_right]),
      (`ForestLateBudget.budget, #[`ForestBucketBudget.charge, `IslandPortGateNormal.shape, `Nat.pow_le_pow_right])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestLateBudget
