-- Adapted from StripPoolRates and StripPoolWindow. Smaller step for post-selection.
-- Lean 4.30.0-rc2. Explicit bounds for up to 33 same-key groups with a common first index.
import StripPoolWindow
namespace IslandPortRatioFine
open ForestGateFamily GuardLinkFan IslandPortRatioPoolWord StripPoolFrequent
noncomputable section
def step (n : ℕ) := 3001*height n/100000
def size (n : ℕ) := 2^(97*height n/100-2)
def floor (n m : ℕ) := 2^(97*height n/100-3-m*step n)
variable {n v : ℕ}
theorem room (a : 2^128≤n) : 100000000≤height n ∧ bits n≤height n + height n/1000000 := by
  have b : 100000000≤height n ∧ 1000000*((n+2)^6-(n+1)^6+1)≤height n := by
    have l : 1000000000≤n := by omega
    unfold height;rw [Nat.le_div_iff_mul_le (by decide : 0<10),Nat.le_div_iff_mul_le (by decide : 0<10)]
    clear a;obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le l
    ring_nf;omega
  unfold bits cut;omega

theorem rates (a : 2^128≤n) (p : 2^(46*height n/1000)<v) :
    ∃ D t, 2*size n≤N n-1 ∧
    2^bits n*later n+2^bits n*D≤v*size n ∧ v≤2^t*D ∧ 64≤D ∧ t+1=step n := by
  obtain ⟨h,b⟩ := room a
  let T := step n-2
  let R := 2^T
  let D := v/R
  have z : 0<R := Nat.two_pow_pos _
  have u : R*D≤v := Nat.mul_div_le _ _
  have g : later n ≤ D := by
    apply (Nat.le_div_iff_mul_le z).mpr
    apply le_trans _ p.le
    rw [later,show R=2^T by rfl,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold T step;omega)
  have c : 64≤D := (Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : 6≤height n/100)).trans g
  have j : v≤2^(T+1)*D := by
    have r : v<R*(D+1) := by
      have l := (Nat.div_lt_iff_lt_mul z).mp (Nat.lt_succ_self (v/R))
      rw [mul_comm];exact l
    have w := Nat.le_mul_of_pos_right R (by omega : 0<D)
    rw [pow_succ,mul_right_comm];change v≤R*D*2;rw [mul_add,mul_one] at r;omega
  refine ⟨D,T+1,?_,?_,j,c,by unfold T step;omega⟩
  · have q := Nat.two_pow_pos (97*height n/100-2)
    unfold size N
    conv_rhs => rw [show 97*height n/100=97*height n/100-2+2 by omega,pow_add]
    omega
  have e : 2*2^bits n≤R*size n := by
    rw [show R=2^T by rfl,size,←pow_add,←pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by unfold T step;omega)
  calc
    _ ≤ 2^bits n*D+2^bits n*D := Nat.add_le_add_right (Nat.mul_le_mul_left _ g) _
    _ = (2*2^bits n)*D := by ring
    _ ≤ R*size n*D := Nat.mul_le_mul_right _ e
    _ = R*D*size n := mul_right_comm .. 
    _ ≤ v*size n := Nat.mul_le_mul_right _ u

theorem gain (a : 2^128≤n) {m Y : ℕ} (l : m≤32)
    (e : size n≤Y*2^(m*step n)) : floor n m<Y := by
  have h := (room a).1
  have r := Nat.mul_le_mul_right (step n) l
  by_contra! u
  have b := e.trans (Nat.mul_le_mul_right _ u)
  rw [size,floor,←pow_add] at b
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp b
  unfold step at *;omega

theorem last (a : 2^128≤n) {m : ℕ} (l : m≤32) :
    9*height n/1000≤97*height n/100-3-m*step n := by
  have h := (room a).1
  have r := Nat.mul_le_mul_right (step n) l
  unfold step at *;omega
#print axioms rates
#print axioms last
end
end IslandPortRatioFine
