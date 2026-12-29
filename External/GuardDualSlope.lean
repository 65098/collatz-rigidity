-- Lean 4.30.0-rc2. Quantitative contraction across arbitrary pairs of columns and arms.
import GuardDualOrder
namespace GuardDualSlope
open GuardDualTable GuardDualSync GuardDualStrip GuardDualOrder ForestGateFamily ForestDualGate
open StripGateDual StripGateClock IslandPortGateDest GateTest Finset Classical FloorVisits Clock24 CrossScale
noncomputable section
variable {n : ℕ} {S : Finset ℕ} {D : ℕ → Data n}
def out (F : Data n) (j : Fin (n+1)) (b : Bool) := if b then F.v j else F.z j
def sep (F G : Data n) (j : Fin (n+1)) (b : Bool) := out G j b-out F j b
theorem slopes {x z m o B h : ℕ} (p : Landing (2^B) x z m) (q : odds x m=o)
    (a : 2^h≤x) (b : x<2^(h+1)) (s : B<h) (r : 4*o≤2^B) :
    3^o*2^h≤2^m*2^B ∧ 2^m*2^B≤8*(3^o*2^h) := by
  obtain ⟨l,u⟩ := GuardPackSpace.line p q
  have d : 0<m := by
    by_contra! e
    have t := p.1
    rw [show m=0 by omega] at t
    change x=z at t
    have := Nat.pow_lt_pow_right (by decide : 1<2) s
    have := p.2.1
    omega
  have f := highSide p d
  rw [pow_succ] at b
  refine ⟨(Nat.mul_le_mul_left _ a).trans (l.trans (Nat.mul_le_mul_left _ p.2.1)),?_⟩
  linarith only [u,Nat.mul_le_mul_left (2^m) f.le,Nat.mul_le_mul_left (2^m) r,
    Nat.mul_le_mul_left (3^o) b.le]

def position (a m t c x : ℕ) := a*(x+t)/m+c
theorem estimate {a m t c x y B h : ℕ} (u : a*2^h≤m*2^B) (v : m*2^B≤8*(a*2^h))
    (p : 0<m) (f : x≤y) :
    let d := position a m t c y-position a m t c x
    2^h*d ≤ 2^B*(y-x)+2^h ∧ 2^B*(y-x) ≤ 8*2^h*(d+1) := by
  let z := fun x => a*(x+t)/m
  have w (x) : m*z x≤a*(x+t) ∧ a*(x+t)<m*(z x+1) :=
    ⟨Nat.mul_div_le _ _,((Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_self _)).trans_eq (mul_comm ..)⟩
  have e : z x≤z y := Nat.div_le_div_right (Nat.mul_le_mul_left _ (by omega))
  let d := z y-z x
  have d1 : z x+d=z y := Nat.add_sub_of_le e
  have d2 := Nat.add_sub_of_le f
  have k : m*d ≤ a*(y-x)+m ∧ a*(y-x) ≤ m*(d+1) := by
    constructor <;> linarith only [(w x).1,(w x).2,(w y).1,(w y).2,
      congrArg (fun r => m*r) d1,congrArg (fun r => a*r) d2]
  have g : position a m t c y-position a m t c x=d := Nat.add_sub_add_right _ _ _
  dsimp only
  rw [g]
  constructor
  · apply Nat.le_of_mul_le_mul_left _ p
    linarith only [Nat.mul_le_mul_right (y-x) u,Nat.mul_le_mul_left (2^h) k.1]
  apply Nat.le_of_mul_le_mul_left _ p
  linarith only [Nat.mul_le_mul_right (y-x) v,Nat.mul_le_mul_left (2^h) k.2]

theorem clock {h m : ℕ} (a : 2^128≤n) (p : ForestGateUniversal.InBlock h n)
    (e : m≤6*h) : 4*m≤2^height n := by
  obtain ⟨_,g,r,_,w⟩ := (ForestDualGate.params a p).1
  have b : 6*h<2^gap h := Nat.lt_log2_self
  have k : 1000000≤h := (ForestDualGate.params a p).1.1
  have z := Nat.pow_le_pow_right (by decide : 0<2) (by omega : gap h+2≤height n)
  rw [pow_add] at z;omega

theorem scale (a : 2^128≤n) (g : Grid S D) {i k} (u : i∈S) (v : k∈S)
    (e : low (D i)≤low (D k)) (j : Fin (n+1)) (b : Bool) :
    let H := 2^(D k).h j
    let d := sep (D i) (D k) j b
    let d0 := 2^height n*(low (D k)-low (D i))
    H*d≤d0+H ∧ d0≤8*H*(d+1) := by
  obtain ⟨h,f,l,r,m,t,_⟩ := (g.1.1 k v).2 j
  have c := (mem_filter.mp f).1
  have z := (mem_filter.mp (edgeOf c)).2.1
  have w := StripGateDual.room c
  have y : height n<(D k).h j := by have := h.1;unfold height;omega
  obtain ⟨li,ri⟩ := representation g u v j
  obtain ⟨lk,rk⟩ := representation g v v j
  cases b
  · obtain ⟨b1,b2⟩ := slopes l (o:=o (D k) j) rfl z (by omega) y
      (clock a h ((ForestGateFiber.oddCount _ _).trans m))
    simp only [sep,out,Bool.false_eq_true,↓reduceIte,li,lk]
    exact estimate (t:=add (D k) j) (c:=L (D k) j) b1 b2 (Nat.two_pow_pos _) e
  obtain ⟨b1,b2⟩ := slopes r (o:=p (D k) j) rfl (z.trans (Nat.le_succ _)) w y
    (clock a h ((ForestGateFiber.oddCount _ _).trans t))
  simp only [sep,out,↓reduceIte,ri,rk,V,add_assoc]
  exact estimate (t:=add (D k) j+1) (c:=R (D k) j) b1 b2 (Nat.two_pow_pos _) e
#print axioms scale
end
end GuardDualSlope
