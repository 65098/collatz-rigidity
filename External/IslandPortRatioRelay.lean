-- Lean 4.30.0-rc2. Signed displacements cancel table-dependent floors.
import IslandPortRatioShift
import ForestPivotPacking
namespace IslandPortRatioRelay
open GuardDualTable GuardDualOrder GuardDualStrip ForestLateTable StripTriStamp
open GuardLinkFan ForestGateFamily ForestPivotPacking
noncomputable section
variable {n : ℕ}
abbrev Col (n : ℕ) := Fin (n+1)
def dx (P : Port n) (x : ℕ) : ℤ :=
  (GuardDualStrip.low (P.D x):ℤ)-GuardDualStrip.low (P.D P.i)
def dz (P : Port n) (x : ℕ) (j : Col n) (b : Bool) : ℤ :=
  if b then ((P.D x).v j:ℤ)-(P.D P.i).v j else ((P.D x).z j:ℤ)-(P.D P.i).z j
def mult (P : Port n) (j : Col n) (b : Bool) : ℕ :=
  if b then 3^p (P.D P.i) j else 3^o (P.D P.i) j
def den (P : Port n) (j : Col n) (b : Bool) : ℕ :=
  if b then 2^(P.D P.i).t j else 2^(P.D P.i).m j
def Valid (P : Port n) (x : ℕ) := Kept P.S P.D ∧ P.i∈P.S ∧ x∈P.S
def Tight (n h : ℕ) (s : ℤ) := (2:ℤ)^height n*|s| ≤ 16*2^h

theorem floor {a m : ℕ} (t x y r : ℕ) (u : 0<m) :
    |(a:ℤ)*((x:ℤ)-y)-(m:ℤ)*(((a*(x+t)/m+r:ℕ):ℤ)-((a*(y+t)/m+r:ℕ):ℤ))|≤m := by
  have h (z : ℕ) : (m:ℤ)*((a*(z+t)/m:ℕ):ℤ) ≤ (a:ℤ)*(z+t) ∧
      (a:ℤ)*(z+t)<(m:ℤ)*((a*(z+t)/m:ℕ):ℤ)+m := by
    have p := Nat.mul_div_le (a*(z+t)) m
    have q := (Nat.div_lt_iff_lt_mul u).mp (Nat.lt_succ_self (a*(z+t)/m))
    rw [mul_comm _ m,Nat.mul_succ] at q
    exact_mod_cast And.intro p q
  simp only [Nat.cast_add]
  rw [abs_le]
  constructor <;> linarith only [(h x).1,(h x).2,(h y).1,(h y).2]

theorem price {P : Port n} {x : ℕ} (d : Valid P x) (j : Col n) (b : Bool) :
    |(mult P j b:ℤ)*dx P x-(den P j b:ℤ)*dz P x j b|≤(den P j b:ℤ) := by
  have u := representation d.1.1.1.1 d.2.2 d.2.1 j
  have v := representation d.1.1.1.1 d.2.1 d.2.1 j
  cases b
  · simp only [dx,dz,mult,den,Bool.false_eq_true,↓reduceIte,u.1,v.1,Z]
    exact floor _ _ _ _ (Nat.two_pow_pos _)
  simp only [dx,dz,mult,den,↓reduceIte,u.2,v.2,GuardDualOrder.V,add_assoc]
  exact floor _ _ _ _ (Nat.two_pow_pos _)

theorem residue {P : Port n} {x : ℕ} (d : Valid P x) (j : Col n) (b : Bool) :
    (radix n:ℤ)∣dz P x j b := by
  have h := d.1.2.2.1 x d.2.2 P.i d.2.1 j
  cases b
  · have s : (P.D x).z j%(radix n)=(P.D P.i).z j%(radix n) :=
      congrArg (fun u : Tag => u.2.2.1) h
    exact (Nat.modEq_iff_dvd).mp (show Nat.ModEq (radix n) _ _ from s.symm)
  have s : (P.D x).v j%(radix n)=(P.D P.i).v j%(radix n) :=
      congrArg (fun u : Tag => u.2.2.2) h
  exact (Nat.modEq_iff_dvd).mp (show Nat.ModEq (radix n) _ _ from s.symm)

structure Link (P Q : Port n) (h : ℕ) where
  j : Col n
  k : Col n
  b : Bool
  c : Bool
  atH : (P.D P.i).h j=h
  numer : mult P j b=mult Q k c
  denom : den P j b=den Q k c
variable {P Q : Port n} {x y h : ℕ}
def Equal (T : Link P Q h) (x y : ℕ) := dz P x T.j T.b=dz Q y T.k T.c

theorem compare (d : Valid P x) (e : Valid Q y) (T : Link P Q h) :
    |(mult P T.j T.b:ℤ)*(dx P x-dx Q y)-
      (den P T.j T.b:ℤ)*(dz P x T.j T.b-dz Q y T.k T.c)| ≤ 2*(den P T.j T.b:ℤ) := by
  have a := price d T.j T.b
  have b := price e T.k T.c
  rw [← T.numer,← T.denom] at b
  rw [abs_le] at a b ⊢
  constructor <;> linarith

theorem scale (a : 2^128≤n) (d : Valid P x) (T : Link P Q h) :
    (2:ℤ)^height n*den P T.j T.b≤8*(mult P T.j T.b*2^h:ℤ) ∧
    (mult P T.j T.b:ℤ)*2^h≤den P T.j T.b*(2:ℤ)^height n := by
  have u := d.1.1.1.1.1.1 P.i d.2.1
  rw [← congrArg (fun r => (2:ℤ)^r) T.atH]
  cases e : T.b
  · exact_mod_cast (show 2^height n*den P T.j false≤8*(mult P T.j false*2^(P.D P.i).h T.j) ∧
      mult P T.j false*2^(P.D P.i).h T.j≤den P T.j false*2^height n from ForestCoreSlope.left a u T.j)
  exact_mod_cast (show 2^height n*den P T.j true≤8*(mult P T.j true*2^(P.D P.i).h T.j) ∧
      mult P T.j true*2^(P.D P.i).h T.j≤den P T.j true*2^height n from ForestCoreSlope.right a u T.j)

theorem tighten (a : 2^128≤n) (d : Valid P x) (e : Valid Q y) (T : Link P Q h)
    (b : Equal T x y) : Tight n h (dx P x-dx Q y) := by
  have u := compare d e T
  have r := (scale a d T).1
  have v : 0<(mult P T.j T.b:ℤ) := by unfold mult;split <;> positivity
  unfold Equal at b
  rw [b,sub_self,mul_zero,sub_zero,abs_mul,abs_of_pos v] at u
  unfold Tight
  apply le_of_mul_le_mul_left _ v
  linarith only [mul_le_mul_of_nonneg_left u (show (0:ℤ)≤2^height n by positivity),r]

theorem jump {H : ℕ} (a : 2^128≤n) (d : Valid P x) (e : Valid Q y)
    (T : Link P Q h) (b : Tight n H (dx P x-dx Q y)) :
    |dz P x T.j T.b-dz Q y T.k T.c|≤16*(2:ℤ)^(H-h)+2 := by
  have l := (scale a d T).2
  have v : 0<(den P T.j T.b:ℤ) := by unfold den;split <;> positivity
  have u : 0<(mult P T.j T.b:ℤ) := by unfold mult;split <;> positivity
  have s : (mult P T.j T.b:ℤ)*|dx P x-dx Q y| ≤ (den P T.j T.b:ℤ)*(16*2^(H-h)) := by
    unfold Tight at b
    apply le_of_mul_le_mul_left _ (show (0:ℤ)<2^h by positivity)
    have f : (2:ℤ)^H≤2^h*2^(H-h) := by
      rw [← pow_add];exact pow_le_pow_right₀ (by decide) (by omega)
    linarith only [mul_le_mul_of_nonneg_right l (abs_nonneg (dx P x-dx Q y)),
      mul_le_mul_of_nonneg_left b v.le,mul_le_mul_of_nonneg_left f v.le]
  have m := compare d e T
  rw [abs_le] at m
  apply le_of_mul_le_mul_left _ v
  rw [← abs_of_pos v,← abs_mul,abs_le,abs_of_pos v]
  rw [← abs_of_pos u,← abs_mul,abs_le] at s
  constructor <;> linarith only [m,s]

theorem propagate {H : ℕ} (a : 2^128≤n) (d : Valid P x) (e : Valid Q y)
    (T : Link P Q h) (b : Tight n H (dx P x-dx Q y))
    (s : 16*2^(H-h)+2<radix n) : Equal T x y ∧ Tight n h (dx P x-dx Q y) := by
  suffices f : Equal T x y from ⟨f,tighten a d e T f⟩
  unfold Equal
  by_contra f
  have c := dvd_sub (residue d T.j T.b) (residue e T.k T.c)
  have g : (radix n:ℤ) ∣ |dz P x T.j T.b-dz Q y T.k T.c| := by
    rcases le_total 0 (dz P x T.j T.b-dz Q y T.k T.c) with j|j
    · rwa [abs_of_nonneg j]
    rwa [abs_of_nonpos j,dvd_neg]
  have q := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr f)) g
  exact (not_le_of_gt (by exact_mod_cast s : 16*(2:ℤ)^(H-h)+2<radix n)) (q.trans (jump a d e T b))
#print axioms propagate
end
end IslandPortRatioRelay
