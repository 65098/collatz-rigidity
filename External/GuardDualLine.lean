-- Lean 4.30.0-rc2. A common nonexpanding prediction, no asymptotic error.
import GuardDualSync
namespace GuardDualLine
open GuardDualTable GuardDualSync ForestGateFamily ForestGateUniversal ForestDualTriple
open ForestDualGate GateTest Finset Classical Filter IslandPortDigitAfter
open CrossScale Clock24 FloorVisits
noncomputable section
variable {n : ℕ}
theorem band {x v z o p m t B : ℕ}
    (l : Landing (2^B) x z m) (r : Landing (2^B) (x+1) v t)
    (q : odds x m=o) (g : odds (x+1) t=p) (s : 2^B≤x) :
    let a := 2^t*3^o
    let b := 2^m*3^p
    a*v ≤ b*z+a*(p+1) ∧ b*z ≤ a*v+b*o := by
  obtain ⟨i,j⟩ := GuardPackSpace.line l q
  obtain ⟨u,w⟩ := GuardPackSpace.line r g
  have h : 3^p≤2^t := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos B)
    exact (Nat.mul_le_mul_left _ (show 2^B≤x+1 by omega)).trans (u.trans
      (Nat.mul_le_mul_left _ r.2.1))
  dsimp only
  constructor
  · linarith only [Nat.mul_le_mul_left (3^o) w,Nat.mul_le_mul_left (3^p) i,
      Nat.mul_le_mul_left (3^o) h]
  linarith only [Nat.mul_le_mul_left (3^o) u,Nat.mul_le_mul_left (3^p) j,
    Nat.zero_le (3^o*3^p)]
def A (D : Data n) (j : Fin (n+1)) := 2^D.t j*3^o D j
def B (D : Data n) (j : Fin (n+1)) := 2^D.m j*3^p D j
def big (D : Data n) (j : Fin (n+1)) := max (A D j) (B D j)
def small (D : Data n) (j : Fin (n+1)) := min (A D j) (B D j)
def src (D : Data n) (j : Fin (n+1)) := if B D j≤A D j then D.z j else D.v j
def dst (D : Data n) (j : Fin (n+1)) := if B D j≤A D j then D.v j else D.z j
def left (D : Data n) (j : Fin (n+1)) := if B D j≤A D j then o D j else p D j+1
def pred (D : Data n) (j : Fin (n+1)) (x : ℕ) := small D j*x/big D j
def delta (D : Data n) (j : Fin (n+1)) := dst D j+left D j-pred D j (src D j)
def bound (n : ℕ) := 2*M n

theorem label {D : Data n} (d : Ok D) (j : Fin (n+1)) :
    dst D j+left D j=pred D j (src D j)+delta D j ∧ delta D j<bound n := by
  obtain ⟨⟨a,h⟩,f,l,r,i,t,_⟩ := d.2 j
  have s : 2^height n≤X D j :=
    (Nat.pow_le_pow_right (by decide : 0<2) (by unfold height;omega : height n≤D.h j)).trans
      (mem_filter.mp (StripGateDual.edgeOf (mem_filter.mp f).1)).2.1
  have u := band (o:=o D j) (p:=p D j) l r rfl rfl s
  change A D j*D.v j≤B D j*D.z j+A D j*(p D j+1) ∧
    B D j*D.z j≤A D j*D.v j+B D j*o D j at u
  have R : o D j+p D j+1<bound n := by
    have b : o D j≤6*D.h j := (ForestGateFiber.oddCount _ _).trans i
    have c : p D j≤6*D.h j := (ForestGateFiber.oddCount _ _).trans t
    unfold bound M;omega
  have g {a b x y L U : ℕ} (v : 0<a) (e : b≤a)
      (l : b*x≤a*y+b*L) (r : a*y≤b*x+a*U) (k : L+U<bound n) :
      y+L=b*x/a+(y+L-b*x/a) ∧ y+L-b*x/a<bound n := by
    have c : b*x/a≤y+L := by
      apply Nat.div_le_of_le_mul
      rw [mul_add]
      exact l.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ e) _)
    have t : y≤b*x/a+U := by
      have m := (Nat.div_lt_iff_lt_mul v).mp (Nat.lt_succ_self (b*x/a))
      by_contra! q
      have z := Nat.mul_le_mul_left a q
      rw [Nat.mul_succ,mul_add] at z
      rw [Nat.succ_mul] at m
      linarith only [m,r,z]
    omega
  unfold delta pred big small left src dst
  by_cases w : B D j≤A D j
  · simp only [if_pos w,max_eq_left w,min_eq_right w]
    exact g (by unfold A;positivity) w u.2 u.1 (by omega)
  simp only [if_neg w,max_eq_right (le_of_not_ge w),min_eq_left (le_of_not_ge w)]
  exact g (by unfold B;positivity) (le_of_not_ge w) u.1 u.2 (by omega)
#print axioms label
end
end GuardDualLine
