import CapBudgetCore
import CapGood

/-! One cylinder and one constant for all finite horizons. -/
namespace CapBudget

theorem cylinder :
    ∃ m a B : ℕ, ∀ N V : ℕ, B*(N+1)^2 ≤ 2^V → ∀ n ≥ m, n ≤ N →
      ∀ y : ℕ, y ≡ a [MOD 3^m] → 1/4 ≤ CapMean.value n V y :=
  positive (F:=CapGood.G) CapGood.initial CapGood.transition CapGood.fill

/-- An explicit integer logarithmic cutoff suffices. -/
theorem logarithmic (B n : ℕ) :
    B*(n+1)^2 ≤ 2^(B.log2+3+2*n.succ.log2) := by
  have a : B ≤ 2^(B.log2+1) := Nat.lt_log2_self.le
  have b : n+1 ≤ 2^(n.succ.log2+1) := Nat.lt_log2_self.le
  apply le_trans (Nat.mul_le_mul a (Nat.pow_le_pow_left b 2))
  rw [←pow_mul,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

#print axioms cylinder
#print axioms logarithmic
end CapBudget
