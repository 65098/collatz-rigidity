-- Lean 4.30.0-rc2. An unbounded-clock test: only the difference of the adjusted exponents matters.
import StripPoolLoss
namespace StripPoolLong
open GuardDualFuture ForestGateFamily GuardDualTable StripPoolAfter StripPoolClock
open StripNearTest StripPreSpan StripPoolCharge FloorVisits CrossScale Clock24 Finset
open GuardLinkTopWindow ForestLateList StripFuzzySpan StripPoolSample
noncomputable section
variable {n x y z v t u r s p q l m a b : ℕ}
open StripPoolLoss StripPoolShield StripPoolPhase
def cheap (n x t : ℕ) :=
  ((↑(4*GuardLinkTopWindow.K n : ℕ):ℝ)+1)*toll x t ≤ 1
def shiftedClose (n x y p q l m : ℕ) :=
  Close (4*GuardLinkTopWindow.K n) (3^p*(2^l*x)) (3^q*(2^m*y))

theorem scale (e : cheap n x t) (h : shiftedClose n x y p q l m) :
    GuardLinkTopWindow.K n*(3^(p+odds y u)*(2^(t+l)*run x t)) ≤
      (GuardLinkTopWindow.K n+1)*(3^(q+odds x t)*(2^(u+m)*run y u)) := by
  let k := GuardLinkTopWindow.K n
  have k0 : 0<k := Nat.two_pow_pos _
  have L : 4*k*(2^t*run x t)≤(4*k+1)*(3^odds x t*x) := tight e
  have g := OddCharge.ordered y u
  unfold OddCharge.base OddCharge.top at g
  rw [pow_add 3 p,pow_add 3 q,pow_add 2 t,pow_add 2 u]
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<16*k)
  change 4*k*(3^p*(2^l*x))≤(4*k+1)*(3^q*(2^m*y)) ∧ _ at h
  unfold k at *
  let k := GuardLinkTopWindow.K n
  linarith only [Nat.mul_le_mul_left (4*k*3^p*2^l*3^odds y u) L,
    Nat.mul_le_mul_left ((4*k+1)*3^odds x t*3^odds y u) h.1,
    Nat.mul_le_mul_left ((4*k+1)^2*3^q*2^m*3^odds x t) g,
    Nat.mul_le_mul_right (3^q*3^odds x t*2^m*2^u*run y u) (by omega : 1≤8*k)]

theorem deny (S : Shield n z v)
    (L : Landing (2^height n) x z t) (R : Landing (2^height n) y v u)
    (a0 : p+odds y u ≤ q+odds x t+depth n) (b0 : q+odds x t ≤ p+odds y u+depth n)
    (e : cheap n x t) (f : cheap n y u) :
    ¬shiftedClose n x y p q l m := by
  intro h
  have g := scale (u:=u) e h
  have h' : shiftedClose n y x q p m l := ⟨h.2,h.1⟩
  have k := scale (u:=t) f h'
  rw [L.1,R.1] at g k
  let d := min (p+odds y u) (q+odds x t)
  have c : Landing (2^height n) z z 0 := ⟨rfl,L.2.1,by intro i h;omega⟩
  have b : Landing (2^height n) v v 0 := ⟨rfl,R.2.1,by intro i h;omega⟩
  apply S.2 z 0 v 0 c b (Nat.zero_le _) (Nat.zero_le _)
    (p+odds y u-d) (by unfold d;omega) (q+odds x t-d) (by unfold d;omega) (t+l) (u+m)
  apply StripPoolScale.cancel (by positivity : 0<3^d)
  rw [←mul_assoc,←mul_assoc (3^d) (3^(q+odds x t-d)),←pow_add,←pow_add,
    Nat.add_sub_of_le (min_le_left ..),Nat.add_sub_of_le (min_le_right ..)]
  exact ⟨g,k⟩

theorem price (a0 : 2^128≤n) (L : Landing (2^height n) x z t)
    (f : ¬cheap n x t) :
    1 < ((↑(4*GuardLinkTopWindow.K n : ℕ):ℝ)+1)*toll x t ∧
    3*2^height n+1 < (4*GuardLinkTopWindow.K n+1)*odds x t ∧
    pad n < 2*odds x t := by
  have l : 1 < ((↑(4*GuardLinkTopWindow.K n : ℕ):ℝ)+1)*toll x t := lt_of_not_ge f
  have k : 3*(2:ℝ)^height n+1 < ((↑(4*GuardLinkTopWindow.K n : ℕ):ℝ)+1)*(odds x t:ℝ) := by
    linarith only [mul_lt_mul_of_pos_left l (by positivity : (0:ℝ)<3*(2:ℝ)^height n+1),
      mul_le_mul_of_nonneg_left (budget L) (by positivity : (0:ℝ)≤(↑(4*GuardLinkTopWindow.K n : ℕ):ℝ)+1)]
  have i : 3*2^height n+1 < (4*GuardLinkTopWindow.K n+1)*odds x t := by exact_mod_cast k
  refine ⟨l,i,?_⟩
  have g : 0<GuardLinkTopWindow.K n := Nat.two_pow_pos _
  apply Nat.lt_of_mul_lt_mul_left (a:=GuardLinkTopWindow.K n)
  linarith only [i,(scales a0).1,Nat.mul_le_mul_right (odds x t) g,Nat.zero_le (odds x t)]

#print axioms scale
#print axioms deny
#print axioms price
end
end StripPoolLong
