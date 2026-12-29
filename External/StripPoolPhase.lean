-- Lean 4.30.0-rc2. Compare suffixes at unrelated clocks and unrelated odd counts.
import StripPoolTransfer
import GuardLinkTopWindow
namespace StripPoolPhase
open GuardDualFuture ForestGateFamily GuardDualTable StripPoolAfter StripPoolClock
open StripNearTest StripPreSpan StripPoolCharge FloorVisits CrossScale Clock24 Finset
open GuardLinkTopWindow ForestLateList StripFuzzySpan StripPoolSample
noncomputable section
variable {n x y z v t u r s p q l m a b : ℕ}

def depth (n : ℕ) := horizon n/8
theorem slack (a0 : 2^128≤n) :
    2*(depth n+M n)+3≤horizon n ∧ pad n+8*M n<tol n := by
  have := (StripPoolRates.room a0).1
  have u : 16*M n≤horizon n := by
    have l : 4+(6*(n+2)+3)≤speed n := by
      rw [speed,Nat.le_div_iff_mul_le (by decide : 0<2000),height,Nat.le_div_iff_mul_le (by decide : 0<10)]
      have d : 1000000≤n := by omega
      clear a0
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le d
      ring_nf;omega
    have b : M n≤2^(6*(n+2)+3) := by
      have e := Nat.pow_le_pow_left (Nat.lt_two_pow_self : n+2<2^(n+2)).le 6
      rw [pow_add,pow_mul']
      have := Nat.pow_pos (Nat.two_pow_pos (n+2)) (n:=6)
      unfold M;omega
    apply (Nat.mul_le_mul_left 16 b).trans
    rw [show (16:ℕ)=2^4 by decide,←pow_add]
    exact Nat.pow_le_pow_right (by decide) l
  have v : horizon n≤pad n := by
    unfold horizon pad speed StripPreSpan.g
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have := (scales a0).2.2.2.1
  have : 0<M n := Nat.succ_pos _
  unfold depth;omega

theorem oriented (L : Landing (2^height n) x z t) (R : Landing (2^height n) y v u)
    (h : Close (GuardLinkTopWindow.K n) (3^p*(2^l*x)) (3^q*(2^m*y)))
    (b0 : t≤M n) :
    let c := A (p+odds y u) (t+l)
    let d := A (q+odds x t) (u+m)
    GuardLinkTopWindow.K n*(c*z) ≤ (GuardLinkTopWindow.K n+1)*(d*v)+GuardLinkTopWindow.K n*(c*M n) := by
  intro c d
  have j := (ForestGateFiber.oddCount x t).trans b0
  have f := (GuardLinkTopWindow.line L l).1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ j) _)
  have g := (GuardLinkTopWindow.line R m).2
  unfold c d A
  rw [pow_add 3 p,pow_add 3 q]
  linarith only [Nat.mul_le_mul_left (GuardLinkTopWindow.K n*3^p*3^odds y u) f,
    Nat.mul_le_mul_left ((GuardLinkTopWindow.K n+1)*3^q*3^odds x t) g,
    Nat.mul_le_mul_left (3^odds x t*3^odds y u) h.1]

def test (n a b z v : ℕ) :=
  GuardLinkTopWindow.K n*(a*z) ≤ (GuardLinkTopWindow.K n+1)*(b*v)+GuardLinkTopWindow.K n*(a*M n)

theorem remove (h : test n (A p l) (A q m) z v) (d : r≤l) (e : r≤m) :
    test n (A p (l-r)) (A q (m-r)) z v := by
  have w (k j : ℕ) (l0 : r≤j) : A k j = 2^r*A k (j-r) := by
    unfold A;rw [mul_left_comm,←pow_add,Nat.add_sub_of_le l0]
  rw [w p l d,w q m e] at h
  unfold test at *
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos r)
  linarith only [h]

theorem strip (a0 : 2^128≤n) (Z : z∈shell n) (V : v∈shell n)
    (h : test n a b z v) (k : test n b a v z) :
    a≤8*b ∧ a*z≤b*v+b*(pad n+8*M n) ∧ b*v≤a*z+b*(pad n+8*M n) := by
  obtain ⟨e,_,_,_,d⟩ := scales a0
  have y0 := (mem_Ioc.mp V).2
  have z0 : 2^height n < 2*z := by
    have := (StripPoolRates.room a0).1
    have := (mem_Ioc.mp Z).1
    rw [show 2^height n=2*2^(height n-1) by rw [←pow_succ',Nat.sub_add_cancel (by omega)]]
    omega
  have k0 : 0<GuardLinkTopWindow.K n := Nat.two_pow_pos _
  have c : a*z≤b*v+b*pad n+a*M n := by
    apply Nat.le_of_mul_le_mul_left _ k0
    have y : b*v≤GuardLinkTopWindow.K n*(b*pad n) := by
      rw [mul_left_comm,e];exact Nat.mul_le_mul_left _ y0
    unfold test at h;linarith only [h,y]
  have f := (scales a0).2.2.1
  have r : a≤8*b := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0<z)
    linarith only [c,Nat.mul_le_mul_left b (show v+pad n≤4*z by omega),
      Nat.mul_le_mul_left a (show 2*M n≤z by omega)]
  refine ⟨r,by linarith only [c,Nat.mul_le_mul_right (M n) r],?_⟩
  by_cases o : b*v≤a*z
  · exact o.trans (Nat.le_add_right ..)
  have y : a*z≤GuardLinkTopWindow.K n*(b*pad n) := by
    rw [mul_left_comm,e];exact (le_of_not_ge o).trans (Nat.mul_le_mul_left _ y0)
  apply Nat.le_of_mul_le_mul_left _ k0
  unfold test at k;linarith only [k,y,Nat.zero_le (GuardLinkTopWindow.K n*b*M n)]
#print axioms slack
#print axioms oriented
#print axioms strip
end
end StripPoolPhase
