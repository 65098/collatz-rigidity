-- Lean 4.30.0-rc2, density cache through ForestBucketGrid.
-- With a short residue and the two clock/carry labels fixed, a high word
-- and either landing determine one another.
import ForestBucketGrid
namespace StripTriStamp
open StripGateClock StripGatePixel StripGateBridge StripBucketJoint
open GuardDualTable ForestGateFamily ForestGateUniversal Finset Classical
noncomputable section
variable {n : ℕ}

def radix (n : ℕ) := 2^(gap ((n+2)^6)+2)
abbrev Tag := StripGateFixed.Data × (ℕ × ℕ) × (ℕ × ℕ)
def tag (D : Data n) (j : Fin (n+1)) : Tag :=
  (timers D j,(green D j-hi D j,red D j-hi D j),(D.z j%radix n,D.v j%radix n))
def tags (n : ℕ) : Finset Tag :=
  StripGateFixed.stamps ((n+2)^6) ×ˢ ((range 2 ×ˢ range 3) ×ˢ (range (radix n) ×ˢ range (radix n)))
def U (j w : ℕ) (t : Tag) (z : ℕ) :=
  phase j w z t.1.1.1 t.1.1.2-t.2.1.1
def V (j w : ℕ) (t : Tag) (z : ℕ) :=
  phase j w z t.1.2.1 t.1.2.2-t.2.1.2

theorem pin {D : Data n} (a : 5000≤n) (u : Ok D) (j) :
    hi D j≤green D j ∧ green D j≤hi D j+1 ∧ hi D j≤red D j ∧ red D j≤hi D j+2 := by
  obtain ⟨b,g,f,h,m,r,c,s⟩ := u.2 j
  exact StripGateDual.pinBoth g (tune a b).1
    (show StripGateDual.twin _ _ _ _ (green D j) (red D j) from ⟨_,_,_,_,f,h,m,r,c,s,rfl,rfl⟩)

theorem mem {D : Data n} (a : 5000≤n) (u : Ok D) (j) : tag D j∈tags n := by
  have r := pin a u j
  have t := Nat.mul_le_mul_left 6 (u.2 j).1.2
  have g := (u.2 j).2.2.2.2
  have pos : 0<radix n := Nat.two_pow_pos _
  have h0 : timers D j ∈ StripGateFixed.stamps ((n+2)^6) :=
    StripGateFixed.stamp (x:=X D j) (g.1.trans t) (g.2.1.trans t)
  simp only [tag,tags,mem_product,mem_range]
  exact ⟨h0,⟨by omega,by omega⟩,Nat.mod_lt _ pos,Nat.mod_lt _ pos⟩

theorem recover {D : Data n} (a : 5000≤n) (u : Ok D) (j) :
    U (D.h j) (precision n) (tag D j) (D.z j)=hi D j ∧
    V (D.h j) (precision n) (tag D j) (D.v j)=hi D j := by
  have r := pin a u j
  change green D j-(green D j-hi D j)=hi D j ∧ red D j-(red D j-hi D j)=hi D j
  omega

theorem width {h x i z : ℕ} (a : 5000≤n) (r : InBlock h n) (b : 2^h≤x)
    (e : FloorVisits.Landing (2^height n) x z i) :
    3^Clock24.odds x i * 2^(h+1-precision n) ≤ 2^i*radix n := by
  have w := (tune a r).1
  have f : precision n≤h := by unfold valid span at w;omega
  have v : 3^Clock24.odds x i*2^h≤2^i*2^height n := by
    apply (Nat.mul_le_mul_left _ b).trans
    apply (OddCharge.ordered x i).trans
    exact Nat.mul_le_mul_left _ (e.1.trans_le e.2.1)
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (height n))
  unfold radix
  rw [mul_assoc,← pow_add,show h+1-precision n+height n=h+(gap ((n+2)^6)+2)
    by have := (tune a r).2.2;omega, pow_add,← mul_assoc, mul_right_comm (2^i)]
  exact Nat.mul_le_mul_right _ v

theorem rigid {x y z d r : ℕ} (p : 0<d) (l : d≤z*r)
    (e : z*x/d=z*y/d) (s : x%r=y%r) : x=y := by
  have inc (i j : ℕ) (m : i<j) (k : i%r=j%r) : z*i/d<z*j/d := by
    have t := Nat.mod_add_div i r
    have w := Nat.mod_add_div j r
    have b : i/r<j/r := by
      by_contra! a
      have := Nat.mul_le_mul_left r a
      omega
    have h := Nat.mul_le_mul_left r (show i/r+1≤j/r from b)
    rw [mul_add,mul_one] at h
    have g := Nat.mul_le_mul_left z (show i+r≤j by omega)
    rw [mul_add] at g
    have c := Nat.div_le_div_right (c:=d) ((Nat.add_le_add_left l (z*i)).trans g)
    rw [Nat.add_div_right _ p] at c
    exact c
  rcases lt_trichotomy x y with t|t|t
  · exact ((inc _ _ t s).ne e).elim
  · exact t
  exact ((inc _ _ t s.symm).ne e.symm).elim

theorem determine {D E : Data n} (a : 5000≤n) (u : Ok D) (v : Ok E) {j k}
    (l : D.h j=E.h k) (m : tag D j=tag E k) (b : hi D j=hi E k) :
    D.z j=E.z k ∧ D.v j=E.v k := by
  have A := pin a u j
  have B := pin a v k
  have f : green D j-hi D j=green E k-hi E k := congrArg (fun x : Tag => x.2.1.1) m
  have g : red D j-hi D j=red E k-hi E k := congrArg (fun x : Tag => x.2.1.2) m
  have P : green D j=green E k := by omega
  have Q : red D j=red E k := by omega
  have L := (mem_filter.mp (StripGateDual.edgeOf (mem_filter.mp (u.2 j).2.1).1)).2.1
  have i : D.m j=E.m k := congrArg (fun x : Tag => x.1.1.1) m
  have s : o D j=o E k := congrArg (fun x : Tag => x.1.1.2) m
  have t : D.t j=E.t k := congrArg (fun x : Tag => x.1.2.1) m
  have r : GuardDualTable.p D j=GuardDualTable.p E k := congrArg (fun x : Tag => x.1.2.2) m
  unfold green at P
  unfold red at Q
  rw [← i,← s,← l] at P
  rw [← t,← r,← l] at Q
  exact ⟨rigid (by positivity) (width a (u.2 j).1 L (u.2 j).2.2.1) P
      (congrArg (fun x : Tag => x.2.2.1) m),
    rigid (by positivity) (width a (u.2 j).1 (L.trans (Nat.le_succ _)) (u.2 j).2.2.2.1) Q
      (congrArg (fun x : Tag => x.2.2.2) m)⟩

#print axioms width
#print axioms rigid
#print axioms determine
end
end StripTriStamp
