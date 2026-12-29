-- Lean 4.30.0-rc2. Time slots need no edge deletion. Odd slots need one upper strip.
import GuardLinkTopWindow
namespace GuardLinkTopPair
open ForestGateFamily GuardDualTable GuardDualFuture StripPoolAfter StripNearTest
open FloorVisits CrossScale Clock24 StripPreSpan Finset StripPoolVisit GuardLinkTopWindow
variable {n x y z v t u l m : ℕ}
def margin (n : ℕ) := pad n+2*M n
theorem room (a : 2^128≤n) : margin n < tol n := by
  obtain ⟨_,_,h,b,_⟩ := scales a
  have : 0<pad n := Nat.two_pow_pos _
  unfold margin;omega
theorem lower (a : 2^128≤n) (Z : z∈shell n) : 2^height n<2*z := by
  have h := (StripPoolRates.room a).1
  have := (mem_Ioc.mp Z).1
  rw [show 2^height n=2*2^(height n-1) by rw [←pow_succ',Nat.sub_add_cancel (by omega)]]
  omega

theorem timeOrder (a : 2^128≤n) (Z : z∈shell n)
    (L : Landing (2^height n) x z t) (R : Landing (2^height n) y v u) (b : t≤M n)
    (h : Close (GuardLinkTopWindow.K n) (2^l*x) (2^m*y)) (e : u+m≤t+l) :
    odds y u≤odds x t := by
  by_contra! q
  have d : 3*3^odds x t*2^(u+m)≤3^odds y u*2^(t+l) := by
    rw [←pow_succ']
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) q) (Nat.pow_le_pow_right (by decide) e)
  have := GuardLinkTopWindow.compare a L R h d
  have := lower a Z
  have := R.2.1
  have := (ForestGateFiber.oddCount x t).trans b
  obtain ⟨_,_,w,_,g⟩ := scales a
  omega

theorem noTime (a : 2^128≤n) (S : Strong n z v) (Z : z∈shell n) (V : v∈shell n)
    (L : Landing (2^height n) x z t) (R : Landing (2^height n) y v u) (b : t≤M n) (c : u≤M n)
    (h : Close (GuardLinkTopWindow.K n) (2^l*x) (2^m*y)) (e : t+l=u+m) : False := by
  have h' : Close (GuardLinkTopWindow.K n) (2^m*y) (2^l*x) := ⟨h.2,h.1⟩
  have d := (timeOrder a Z L R b h e.ge).antisymm (timeOrder a V R L c h' e.le)
  have U := GuardLinkTopWindow.compare a L R h (c:=1) (by rw [one_mul,e,d])
  have W := GuardLinkTopWindow.compare a R L h' (c:=1) (by rw [one_mul,e,d])
  have := (ForestGateFiber.oddCount x t).trans b
  have := (ForestGateFiber.oddCount y u).trans c
  have := room a
  unfold margin at *
  exact S.1 ⟨by omega,by omega⟩

theorem increasing (a : 2^128≤n) (Z : z∈shell n) (V : v+margin n<2^height n)
    (L : Landing (2^height n) x z t) (R : Landing (2^height n) y v u) (b : t≤M n)
    (h : Close (GuardLinkTopWindow.K n) (2^l*x) (2^m*y)) (e : u+m<t+l) :
    odds y u<odds x t := by
  by_contra! q
  have d : 2*3^odds x t*2^(u+m)≤3^odds y u*2^(t+l) := by
    rw [mul_comm 2,mul_assoc,←pow_succ']
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) q) (Nat.pow_le_pow_right (by decide) e)
  have := GuardLinkTopWindow.compare a L R h d
  have := lower a Z
  have := (ForestGateFiber.oddCount x t).trans b
  unfold margin at V
  omega
#print axioms noTime
#print axioms increasing
end GuardLinkTopPair
