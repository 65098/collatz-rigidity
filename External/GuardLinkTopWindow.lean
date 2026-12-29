-- Lean 4.30.0-rc2. A relative window 256 times wider than Narrow.
import ForestTopResult
import GuardLinkFlowRealCap
namespace GuardLinkTopWindow
open ForestGateFamily GuardDualTable GuardDualFuture StripPoolAfter StripNearTest
open FloorVisits CrossScale Clock24 StripPreSpan Finset StripPoolVisit
variable {n x y z v t u l m c H : ℕ}
def pad (n : ℕ) := 2^(g n-4)
def K (n : ℕ) := 2^(height n-(g n-4))
def wide (n : ℕ) (U : Finset ℕ) := ∀ x∈U,∀ y∈U,Close (K n) x y
theorem scales (a : 2^128≤n) :
    K n * pad n = 2^height n ∧ 256*K n=4*prec n ∧ 8*M n≤pad n ∧
    2*pad n=tol n ∧ 16*pad n≤2^height n := by
  have h := GuardLinkFlowAvoid.high a
  have r := IslandPortRatioBlind.logBound a
  unfold IslandPortRatioWindows.width at r
  have s : M n≤2^StripGateClock.gap ((n+2)^6) := Nat.lt_log2_self
  unfold pad K tol prec g
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [←pow_add,Nat.sub_add_cancel (by omega)]
  · rw [show 256=2^8 by decide, show 4=2^2 by decide,←pow_add,←pow_add]
    congr 1;omega
  · apply le_trans (Nat.mul_le_mul_left 8 s)
    rw [show 8=2^3 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [←pow_succ'];congr 1;omega
  rw [show 16=2^4 by decide,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)
theorem realCap (a : 2^128≤n) (h : ForestGateUniversal.InBlock H n)
    (X : 2^H≤x) (Y : 2^H≤y)
    (p : x≤y+2*2^GuardLinkFlowRealCap.coarse n H)
    (q : y≤x+2*2^GuardLinkFlowRealCap.coarse n H) : Close (K n) x y := by
  have b := GuardLinkFlowAvoid.high a
  have l : height n≤H := by have := h.1;unfold height;omega
  have eq : K n*(2*2^GuardLinkFlowRealCap.coarse n H)=2^H := by
    unfold K GuardLinkFlowRealCap.coarse g
    rw [←pow_succ',←pow_add];congr 1;omega
  constructor
  · apply (Nat.mul_le_mul_left (K n) p).trans
    rw [mul_add,eq,add_mul,one_mul];omega
  apply (Nat.mul_le_mul_left (K n) q).trans
  rw [mul_add,eq,add_mul,one_mul];omega

theorem line (p : Landing (2^height n) x z t) (l : ℕ) :
    2^(t+l)*z ≤ 3^odds x t*(2^l*x)+2^(t+l)*odds x t ∧
    3^odds x t*(2^l*x)≤2^(t+l)*z := by
  obtain ⟨h,k⟩ := GuardPackSpace.line p rfl
  rw [pow_add]
  constructor
  · linarith only [Nat.mul_le_mul_left (2^l) k]
  linarith only [Nat.mul_le_mul_left (2^l) h]
theorem compare (a : 2^128≤n) (L : Landing (2^height n) x z t) (R : Landing (2^height n) y v u)
    (h : Close (K n) (2^l*x) (2^m*y))
    (f : c*3^odds x t*2^(u+m)≤3^odds y u*2^(t+l)) :
    c*z≤v+pad n+c*odds x t := by
  have b : 0<K n := Nat.two_pow_pos _
  have r : 0<3^odds y u := by positivity
  have z0 := (line L l).1
  have v0 := (line R m).2
  have g : K n*(c*z)≤K n*v+v+K n*(c*odds x t) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^(u+m)*2^(t+l))
    linarith only [Nat.mul_le_mul_left (K n*c*2^(u+m)) z0,
      Nat.mul_le_mul_left (c*3^odds x t*2^(u+m)) h.1,
      Nat.mul_le_mul_left ((K n+1)*(2^m*y)) f,
      Nat.mul_le_mul_left ((K n+1)*2^(t+l)) v0]
  apply Nat.le_of_mul_le_mul_left _ b
  rw [mul_add,mul_add,(scales a).1]
  have := R.2.1
  omega
#print axioms compare
end GuardLinkTopWindow
