import CapChoice
import CapBudget

/-! One logarithmic exponent cap works for every depth and every unit. -/
namespace CapFloor
open CapCylinder CapChoice UnitBudgetWords StreamEdge
noncomputable section

theorem uniform : ∃ c : ℝ, 0<c ∧ ∃ B : ℕ, 2^6 ≤ B ∧ Floor c B :=
  CapCylinder.uniform CapBudget.cylinder

def c : ℝ := Classical.choose uniform
theorem c_pos : 0<c := (Classical.choose_spec uniform).1

def B : ℕ := Classical.choose (Classical.choose_spec uniform).2
theorem B_ge : 2^6 ≤ B := (Classical.choose_spec (Classical.choose_spec uniform).2).1
theorem floor : Floor c B := (Classical.choose_spec (Classical.choose_spec uniform).2).2

def V (n : ℕ) := B.log2+3+2*n.succ.log2

theorem logarithmic (n y : ℕ) (u : y%3≠0) : c ≤ CapMean.value n (V n) y :=
  floor n _ (CapBudget.logarithmic B n) y u

theorem branch_lower {y : ℕ} (o : y%2=1) (u : ¬3∣y) (x n : ℕ) :
    ∃ e : ℕ, CapSix.valid y e ∧ CapSix.root y e ≠ x ∧
      branch n (V n) e ⊆ UnitTail.cube (n+1) (V n) ∧
      3/64*c ≤ op (branch n (V n) e) (rho 0) y :=
  avoid floor B_ge (CapBudget.logarithmic B n) o u x

theorem side {y : ℕ} (o : y%2=1) (u : ¬3∣y) (x n : ℕ) :
    ∃ e d : ℕ, CapSix.valid y e ∧ CapSix.root y e ≠ x ∧
      n+1 ≤ d ∧ d ≤ (n+1)*V n ∧
      (3/64*c)/(((n+1)*V n+1-(n+1):ℕ):ℝ) ≤
        op (fixed (branch n (V n) e) d) (rho 0) y :=
  CapChoice.side floor B_ge (CapBudget.logarithmic B n) o u x

#print axioms uniform
#print axioms logarithmic
#print axioms branch_lower
#print axioms side
end
end CapFloor
