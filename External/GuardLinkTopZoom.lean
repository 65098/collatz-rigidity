-- Lean 4.30.0-rc2. Integer separation for two landings in one output window. No top exception.
import GuardLinkTopSlope
namespace GuardLinkTopZoom
open ForestGateFamily GuardDualTable GuardDualFuture StripPoolAfter StripNearTest
open FloorVisits CrossScale Clock24 StripPreSpan Finset StripPoolVisit GuardLinkTopWindow GuardLinkTopPair
variable {n x y z v t u l m c q D : ℕ}
theorem weighted (a : 2^128≤n) (L : Landing (2^height n) x z t) (R : Landing (2^height n) y v u)
    (h : Close (GuardLinkTopWindow.K n) (2^l*x) (2^m*y))
    (f : c*3^odds x t*2^(u+m)≤q*3^odds y u*2^(t+l)) :
    c*z≤q*(v+pad n)+c*odds x t := by
  let k := GuardLinkTopWindow.K n
  have b : 0<k := Nat.two_pow_pos _
  have z0 := (GuardLinkTopWindow.line L l).1
  have v0 := (GuardLinkTopWindow.line R m).2
  have g : k*(c*z)≤k*(q*v)+q*v+k*(c*odds x t) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<2^(u+m)*2^(t+l))
    unfold k
    linarith only [Nat.mul_le_mul_left (GuardLinkTopWindow.K n*c*2^(u+m)) z0,
      Nat.mul_le_mul_left (c*3^odds x t*2^(u+m)) h.1,
      Nat.mul_le_mul_left ((GuardLinkTopWindow.K n+1)*(2^m*y)) f,
      Nat.mul_le_mul_left ((GuardLinkTopWindow.K n+1)*q*2^(t+l)) v0]
  apply Nat.le_of_mul_le_mul_left _ b
  have r : k*pad n=2^height n := (scales a).1
  linarith only [g,Nat.mul_le_mul_left q R.2.1,congrArg (fun z => q*z) r]
theorem separate (a : 2^128≤n) (Z : z∈shell n) (L : Landing (2^height n) x z t)
    (R : Landing (2^height n) y v u) (b : t≤M n)
    (h : Close (GuardLinkTopWindow.K n) (2^l*x) (2^m*y))
    (p : 0<q) (w : v≤z+D)
    (f : (q+1)*3^odds x t*2^(u+m)≤q*3^odds y u*2^(t+l)) :
    2^(height n-1)<q*(D+margin n) := by
  have B := (ForestGateFiber.oddCount x t).trans b
  apply lt_of_lt_of_le (mem_Ioc.mp Z).1
  unfold margin
  linarith only [weighted a L R h f,Nat.mul_le_mul_left q w,
    Nat.mul_le_mul_left (q+1) B,Nat.le_mul_of_pos_left (M n) p]

theorem zoom (a : 2^128≤n) (Z : z∈shell n) (V : v∈shell n)
    (L : Landing (2^height n) x z t) (R : Landing (2^height n) y v u)
    (b : t≤M n) (d : u≤M n)
    (h : Close (GuardLinkTopWindow.K n) (2^l*x) (2^m*y)) (w : v≤z+D) (w' : z≤v+D)
    (s : t+l<u+m) :
    2^(height n-1)<min (2^(u+m-(t+l))) (3^(odds y u-odds x t))*(D+margin n) := by
  have h' : Close (GuardLinkTopWindow.K n) (2^m*y) (2^l*x) := ⟨h.2,h.1⟩
  have o := timeOrder a V R L d h' s.le
  have even : Even (2^(u+m-(t+l))) := by
    obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero (show u+m-(t+l)≠0 by omega)
    rw [e,pow_succ'];exact even_two_mul _
  have odd : Odd (3^(odds y u-odds x t)) := (show Odd (3:ℕ) from ⟨1,rfl⟩).pow
  have ne : 2^(u+m-(t+l))≠3^(odds y u-odds x t) := by
    obtain ⟨k,e⟩ := even
    obtain ⟨g,f⟩ := odd
    omega
  have T : 2^(u+m)=2^(u+m-(t+l))*2^(t+l) := by rw [←pow_add,Nat.sub_add_cancel s.le]
  have O : 3^odds y u=3^(odds y u-odds x t)*3^odds x t := by rw [←pow_add,Nat.sub_add_cancel o]
  rcases ne.lt_or_gt with e|e
  · rw [min_eq_left e.le]
    apply separate a Z L R b h (by positivity) w
    rw [T,O]
    linarith only [Nat.mul_le_mul_left (3^odds x t*2^(u+m-(t+l))*2^(t+l)) (Nat.succ_le_iff.mpr e)]
  rw [min_eq_right e.le]
  apply separate a V R L d h' (by positivity) w'
  rw [T,O]
  linarith only [Nat.mul_le_mul_left (3^odds x t*3^(odds y u-odds x t)*2^(t+l)) (Nat.succ_le_iff.mpr e)]
#print axioms zoom
end GuardLinkTopZoom
