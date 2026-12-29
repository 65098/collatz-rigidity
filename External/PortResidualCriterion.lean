-- Lean 4.30.0-rc2
import PortResidualRim
namespace PortResidualCriterion
open Finset Classical WordClasses CrossScale Clock24 FoldShell HeightGain
open CentralSupport CoverProgress TernaryBand
noncomputable section
variable {d s H y c : ℕ}

open PortResidualBand PortResidualSpan PortResidualSum PortResidualRim
variable {l r m a : ℕ}
def K (c : ℕ) := (51*(2*c))^3
def target (c l r m : ℕ) :=
  K c*((2*m+1)*billAt c l r)<(r+1-l)*3^r
theorem find (q : 2*c*r≤m*m) (u : target c l r m) :
    ∃ d∈Icc l r,K c*CentralSupport.window c d (2*2^d)<3^d := by
  by_contra! h
  apply u.not_ge
  apply le_trans _ (Nat.mul_le_mul_left (K c) (bound (l:=l) q))
  rw [mul_sum,←Nat.card_Icc,←smul_eq_mul (Icc l r).card,←sum_const]
  apply sum_le_sum
  intro d D
  rw [←mul_assoc]
  apply le_trans _ (Nat.mul_le_mul_right _ (h d D))
  rw [←pow_add,Nat.add_sub_of_le (mem_Icc.mp D).2]
theorem sufficient
    (h : ∀ c L : ℕ,∃ l r m,L<l ∧ 2*c*r≤m*m ∧ target c l r m) :
    ∀ x,0<x → GateTest.Converges x := by
  apply CollatzDensity.convergenceFromWindow
  intro c L
  obtain ⟨l,r,m,g,q,u⟩ := h c L
  obtain ⟨d,D,v⟩ := find q u
  exact ⟨d,g.trans_le (mem_Icc.mp D).1,v⟩
theorem reduce (q : 2*c*r≤m*m) (v : 2*a+m≤l)
    (u : K c*(2*m+1)*(2^a*baseBill c l r+(r+1)*(2*3^r)) <
      2^a*((r+1-l)*3^r)) : target c l r m := by
  have h := (Nat.mul_le_mul_left _ (trim q v)).trans_lt u
  unfold target
  apply Nat.lt_of_mul_lt_mul_left (a:=2^a)
  convert h using 1;ring
#print axioms sufficient
#print axioms reduce
end
end PortResidualCriterion
