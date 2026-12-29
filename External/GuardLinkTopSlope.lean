-- Lean 4.30.0-rc2. Slope ordering and strict octave bound for the wide seeded window.
import ForestSeedWide
namespace GuardLinkTopSlope
open ForestGateFamily GuardDualTable GuardDualFuture StripPoolAfter StripNearTest
open FloorVisits CrossScale Clock24 StripPreSpan Finset StripPoolVisit GuardLinkTopWindow GuardLinkTopPair
variable {n x y z v t u l m : ℕ}
def factor (t o u p : ℕ) := 3^o*2^u < 2*(3^p*2^t)
def band (t o u p : ℕ) := factor t o u p ∧ factor u p t o
theorem bound (a : 2^128≤n) (Z : z∈shell n) (V : v+margin n<2^height n)
    (L : Landing (2^height n) x z t) (R : Landing (2^height n) y v u)
    (b : t≤M n) (h : Close (GuardLinkTopWindow.K n) (2^l*x) (2^m*y)) :
    factor (u+m) (odds y u) (t+l) (odds x t) := by
  unfold factor
  by_contra! e
  rw [←mul_assoc] at e
  have := GuardLinkTopWindow.compare a L R h e
  have := lower a Z
  have := (ForestGateFiber.oddCount x t).trans b
  unfold margin at V
  omega

theorem order (a : 2^128≤n) (S : Strong n z v)
    (L : Landing (2^height n) x z t) (R : Landing (2^height n) y v u)
    (b : t≤M n) (c : u≤M n) (h : Close (GuardLinkTopWindow.K n) (2^l*x) (2^m*y)) :
    z<v ↔ 3^odds x t*2^(u+m)<3^odds y u*2^(t+l) := by
  have s := room a
  unfold margin at s
  constructor
  · intro d
    by_contra! e
    have := GuardLinkTopWindow.compare a R L (l:=m) (m:=l) ⟨h.2,h.1⟩ (c:=1) (by rwa [one_mul])
    have := (ForestGateFiber.oddCount y u).trans c
    exact S.1 ⟨by omega,by omega⟩
  intro d
  by_contra! e
  have := GuardLinkTopWindow.compare a L R h (c:=1) (by rw [one_mul];exact d.le)
  have := (ForestGateFiber.oddCount x t).trans b
  exact S.1 ⟨by omega,by omega⟩

theorem gap {t o u p : ℕ} (b : band t o u p) (a : t≤u) (h : o≤p) :
    2^(u-t)<2*3^(p-o) ∧ 3^(p-o)<2*2^(u-t) := by
  have e := b.1
  have f := b.2
  unfold factor at e f
  rw [show 2^u=2^(u-t)*2^t by rw [←pow_add,Nat.sub_add_cancel a],
      show 3^p=3^(p-o)*3^o by rw [←pow_add,Nat.sub_add_cancel h]] at e f
  constructor
  · apply lt_of_mul_lt_mul_left _ (by positivity : 0≤(3:ℕ)^o*2^t)
    linarith only [e]
  apply lt_of_mul_lt_mul_left _ (by positivity : 0≤(3:ℕ)^o*2^t)
  linarith only [f]
#print axioms order
#print axioms gap
end GuardLinkTopSlope
