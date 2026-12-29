-- Lean 4.30.0-rc2. The raw odd-count span is at most the landing-clock difference.
import StripPoolDynamic
import ForestSuffixBudget
namespace StripPoolSpan
open GuardDualFuture ForestGateFamily GuardDualTable StripPoolAfter StripPoolClock
open StripNearTest StripPreSpan StripPoolCharge FloorVisits CrossScale Clock24 Finset
noncomputable section
variable {m n K x y z v t u r s p q : ℕ}
theorem monotone (a : 2^128≤n) (Z : z∈shell n)
    (l : Landing (2^height n) x z t) (m : Landing (2^height n) y v u)
    (d : t≤M n) (h : 4*x≤5*y) : odds y u≤odds x t+(u-t) := by
  by_contra! w
  have B := (StripPoolRates.room a).1
  have e : 2^height n=2^(height n-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1≤height n)]
  have sm : odds x t * 8≤2^(height n-1) := by
    have d0 := (ForestGateFiber.oddCount x t).trans_lt (d.trans_lt (StripPoolDepth.capacity a))
    have q : odds x t≤2^(height n/2)*128 := by
      have g := Nat.lt_two_pow_self (n:=height n/2)
      unfold StripPoolDepth.band at d0
      omega
    apply (Nat.mul_le_mul_right _ q).trans
    rw [mul_assoc,show (128:ℕ)*8=2^10 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have big : 12*odds x t+5*v<12*z := by
    have := (mem_Ioc.mp Z).1
    have := m.2.1
    omega
  have grow : 3*3^odds x t*2^u ≤ 3^odds y u*2^t := by
    have m : 2^u≤3^(u-t)*2^t := by
      apply le_trans (Nat.pow_le_pow_right (by decide : 0<2) (show u≤u-t+t by omega))
      rw [pow_add]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    apply le_trans (Nat.mul_le_mul_left _ m)
    rw [←mul_assoc,←pow_succ',←pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  have L := (GuardPackSpace.line l rfl).2
  have R := (GuardPackSpace.line m rfl).1
  have E := Nat.mul_lt_mul_of_pos_left big (by positivity : 0<2^t*2^u)
  linarith only [E,Nat.mul_le_mul_left (2^u) L,Nat.mul_le_mul_left (2^t) R,
    Nat.mul_le_mul_right x grow,Nat.mul_le_mul_left (3^odds y u*2^t) h]
theorem span (a : 2^128≤n) (Z : z∈shell n)
    (l : Landing (2^height n) x z t) (m : Landing (2^height n) y v u)
    (d : t≤M n) (h : 4*x≤5*y) (e : t+p=u+q) :
    odds y u+odds v q≤odds x t+odds z p+max p q := by
  have := monotone a Z l m d h
  have := ForestGateFiber.oddCount v q
  omega

theorem telescope (x : ℕ → ℕ) (h : ∀ i<m,Close K (x i) (x (i+1))) :
    K*x 0 ≤ K*x m+m*x 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have g := ih (fun i I => h i (by omega))
    by_cases b : x (m+1)≤x 0
    · linarith only [g,b,(h m (by omega)).1]
    exact (Nat.mul_le_mul_left _ (le_of_not_ge b)).trans (Nat.le_add_right ..)
theorem loose (a : 2^128≤n) (x : ℕ → ℕ) (g : m≤StripPoolClock.early n+1)
    (h : ∀ i<m,Close (4*prec n) (x i) (x (i+1))) : 4*x 0≤5*x m := by
  have b : 5*m≤4*prec n := by
    have := (StripPoolRates.room a).1
    have u : height n-(StripPreSpan.g n-10) ≤ prec n := Nat.lt_two_pow_self.le
    unfold StripPoolClock.early at g
    unfold StripPreSpan.g at u
    omega
  have k : 0<prec n := Nat.two_pow_pos _
  apply Nat.le_of_mul_le_mul_left _ k
  linarith only [telescope x h,Nat.mul_le_mul_right (x 0) b]
#print axioms monotone
#print axioms span
#print axioms telescope
#print axioms loose
end
end StripPoolSpan
