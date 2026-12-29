import GuardDualLate
import ForestBucketGrid

namespace ForestBucketBudget
open GuardDualSync ForestGateFamily ForestDualGate GateTest Filter Finset
open IslandPortDigitAfter GuardPackShape
open GuardDualStrip (extraFee)
open GuardDualLate (K R T Far)
open ForestBucketGrid (Uniform)
variable {n : ℕ}

def charge (n : ℕ) := 3*(n+1)+(extraFee n+fee n+1)

theorem budget (a : 2^128≤n) :
    ((n+1)^2*((T n+1)^4*(3*R n+1)))*2^(charge n+1) ≤ 2^bits n := by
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
  have s : extra n/2≤height n := by unfold extra height;omega
  have e : 2*(n+1)+4*(extra n/20+1)+(height n-extra n/2+2)+(charge n+1)≤bits n := by
    unfold bits IslandPortGateNormal.lower;omega
  have y : T n+1≤2^(extra n/20+1) := by unfold T;rw [pow_succ];have := Nat.two_pow_pos (extra n/20);omega
  have b : 3*R n+1≤2^(height n-extra n/2+2) := by
    unfold R;rw [pow_add];have := Nat.two_pow_pos (height n-extra n/2);omega
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.pow_le_pow_left (Nat.lt_two_pow_self : n+1<2^(n+1)).le 2)
    (Nat.mul_le_mul (Nat.pow_le_pow_left y 4) b))).trans
  rw [← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∃ (S : Finset ℕ) (D : ℕ → GuardDualTable.Data n), Uniform S D ∧
      (∀ i∈S, Far (K n) (T n) (D i)) ∧ 2^bits n < (S.card+1)*2^(charge n+1) := by
  apply ((ForestBucketGrid.forced bad).and_eventually (eventually_ge_atTop (2^128))).mono
  rintro n ⟨⟨S,D,g,h⟩,a⟩
  have p : 2^height n≤K n*R n := by
    rw [K,R,← pow_add,Nat.add_sub_of_le (by unfold extra height;omega : extra n/2≤height n)]
  obtain ⟨U,t,w,f,e⟩ := GuardDualLate.trim g.1 (Nat.two_pow_pos _) p (T n)
  refine ⟨U,D,⟨w,fun i l => g.2.1 i (t l),fun i l j m => g.2.2 i (t l) j (t m)⟩,f,?_⟩
  change 2^bits n<(S.card+1)*2^charge n at h
  have v := budget a
  rw [pow_succ 2 (charge n)] at v ⊢
  linarith only [h,v,Nat.mul_le_mul_right (2^charge n) e]

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestBucketBudget.budget, #[`ForestBucketBudget.charge, `Nat.pow_le_pow_right]),
      (`ForestBucketBudget.forced, #[`ForestBucketGrid.forced, `GuardDualLate.trim, `ForestBucketBudget.budget])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestBucketBudget
