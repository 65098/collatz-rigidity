-- Lean 4.30.0-rc2. Exponential forward avoidance of other rows' initial segments.
import GuardLinkSharpReach
namespace GuardLinkSharpLong
open GuardLinkSharpReach GuardLinkSharpGroups GuardLinkSharpCount
open ForestGateFamily GuardDualTable GuardDualSlope IslandPortRatioFutureCode
open Finset Classical IslandPortRatioDirectPack IslandPortRatioGroupLayer IslandPortRatioGroupTrim
open CrossScale Clock24 IslandPortRatioFutureAvoid Filter GateTest IslandPortRatioGroupJoint
open GuardLinkSharpBall
noncomputable section
variable {n : ℕ} {D : ℕ → Data n} {R : Finset ℕ}

theorem price (a : 2^128≤n) {q r : ℕ}
    (s : q+r≤790907*height n/1000000) :
    (2*fee n (2^q)+1)*2^r≤lower n := by
  have size : 1000000000*(n+2000)≤height n := by
    rw [height,Nat.le_div_iff_mul_le (by decide : 0<10)]
    have u : 10000≤n := by omega
    clear a
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le u
    ring_nf;omega
  have w : stopAt n+1≤2^((n+1)*6) := by
    rw [pow_mul]
    apply le_trans (show stopAt n+1≤height n by unfold stopAt start GuardLinkSharpBall.gap;omega)
    exact (Nat.div_le_self _ _).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 6)
  have x : 2^q+stopAt n+1≤2^(q+(n+1)*6+1) := by
    have h := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_add_right q ((n+1)*6))
    have k := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_add_left ((n+1)*6) q)
    rw [pow_succ];omega
  have y : fee n (2^q)≤2^(n+1+1+(q+(n+1)*6+1)) := by
    rw [pow_add,pow_succ]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le) x
  have z : 2*fee n (2^q)+1≤2^(n+1+1+(q+(n+1)*6+1)+2) := by
    have := Nat.two_pow_pos (n+1+1+(q+(n+1)*6+1))
    rw [pow_add];omega
  apply (Nat.mul_le_mul_right _ z).trans
  rw [←pow_add,lower]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def Long (D : ℕ → Data n) (R : Finset ℕ) :=
  ∀ q r : ℕ,q+r≤790907*height n/1000000 →
    ∃ U⊆R,2^r<U.card ∧ ∀ i∈U,∀ j∈U,i≠j → ¬Touch D (2^q) i j

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,∃ D : ℕ → Data n,Pool D ∧ ∃ V F G,Structure D V F G ∧ TogetherAt D V F ∧
      Batch D V F ∧ ∃ R⊆V,lower n<R.card ∧ RowSet D R ∧ Long D R := by
  apply ((GuardLinkSharpBudget.forced bad).and_eventually (eventually_ge_atTop (2^128))).mono
  rintro n ⟨⟨D,p,V,F,G,h,t,b,R,u,m,e⟩,a⟩
  exact ⟨D,p,V,F,G,h,t,b,R,u,m,e,fun q r s =>
    GuardLinkSharpReach.select e _ _ ((price a s).trans_lt m)⟩
#print axioms forced
end
end GuardLinkSharpLong
