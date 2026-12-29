-- Lean 4.30.0-rc2. Pair estimates adapted from GuardDualOrder and GuardDualSlope.
-- Here the rows need not belong to a common table or have disjoint future destinations.
import GuardLinkBook
namespace StripLoose
open GuardDualTable GuardDualSync GuardDualStrip GuardDualOrder GuardDualSlope GuardDualHalf
open ForestGateFamily ForestDualGate StripGateDual StripGateClock GateTest
open Finset Classical FloorVisits Clock24 CrossScale GuardPackShape
noncomputable section
variable {n : ℕ} {S : Finset ℕ} {D : ℕ → Data n}
def Base (S : Finset ℕ) (D : ℕ → Data n) :=
  ((∀ i∈S,Ok (D i)) ∧ ∀ i∈S,∀ k∈S,same (D i) (D k)) ∧
    ∀ i∈S,∀ k∈S,fixed (D i) (D k)
def Loose (S : Finset ℕ) (D : ℕ → Data n) :=
  Base S D ∧ Set.InjOn (fun i => low (D i)) S ∧
    ∀ i∈S,∀ k∈S,low (D i)<low (D k) → Shrink (D i) (D k)
theorem ofOrdered (g : GuardDualShift.Ordered S D) : Loose S D :=
  ⟨⟨⟨g.1.1.1,g.1.1.2.1⟩,g.1.2⟩,distinct g.1,g.2.2⟩
theorem repr (g : Base S D) {i k} (u : i∈S) (v : k∈S) (j : Fin (n+1)) :
    (D i).z j=Z (D k) j (low (D i)) ∧ (D i).v j=V (D k) j (low (D i)) := by
  obtain ⟨a,b,c,e,f⟩ := g.1.2 i u k v j
  obtain ⟨m,h⟩ := g.2 i u k v
  have y : X (D i) j=low (D i)+add (D k) j := by
    rw [GuardDualStrip.split (g.1.1 i u),add,m,a];rfl
  obtain ⟨_,_,l,r,_⟩ := (g.1.1 i u).2 j
  have z : (D i).z j=3^o (D i) j*X (D i) j/2^(D i).m j+L (D i) j := (diff l rfl).1
  have w : (D i).v j=3^p (D i) j*(X (D i) j+1)/2^(D i).t j+R (D i) j := (diff r rfl).1
  rw [e,y,b,(h j).1] at z
  rw [f,y,c,(h j).2.1] at w
  exact ⟨z,w⟩

theorem spread (a : 2^128≤n) (g : Base S D) {i k} (u : i∈S) (v : k∈S)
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
  obtain ⟨li,ri⟩ := repr g u v j
  obtain ⟨lk,rk⟩ := repr g v v j
  cases b
  · obtain ⟨b1,b2⟩ := slopes l (o:=o (D k) j) rfl z (by omega) y
      (GuardDualSlope.clock a h ((ForestGateFiber.oddCount _ _).trans m))
    simp only [sep,out,Bool.false_eq_true,↓reduceIte,li,lk]
    exact estimate (t:=add (D k) j) (c:=L (D k) j) b1 b2 (Nat.two_pow_pos _) e
  obtain ⟨b1,b2⟩ := slopes r (o:=p (D k) j) rfl (z.trans (Nat.le_succ _)) w y
    (GuardDualSlope.clock a h ((ForestGateFiber.oddCount _ _).trans t))
  simp only [sep,out,↓reduceIte,ri,rk,V,add_assoc]
  exact estimate (t:=add (D k) j+1) (c:=R (D k) j) b1 b2 (Nat.two_pow_pos _) e

def stride (n : ℕ) := 2^(width n+5)
theorem monotone (g : Base S D) {i k} (u : i∈S) (v : k∈S)
    (e : low (D i)≤low (D k)) (j : Fin (n+1)) (b : Bool) :
    out (D i) j b ≤ out (D k) j b := by
  obtain ⟨l,r⟩ := repr g u v j
  obtain ⟨m,t⟩ := repr g v v j
  cases b
  · simp only [out,Bool.false_eq_true,↓reduceIte,l,m,Z];gcongr
  simp only [out,↓reduceIte,r,t,V];gcongr

theorem loose (a : 2^128≤n) (g : Base S D) (r : Fin (n+1)) (q : Bool)
    (w : ∀ i∈S,∀ k∈S,i≠k → out (D i) r q + stride n ≤ out (D k) r q ∨
        out (D k) r q + stride n ≤ out (D i) r q) : Loose S D := by
  have p : 0<stride n := Nat.two_pow_pos _
  refine ⟨g,?_,?_⟩
  · intro i u k v e
    by_contra ne
    have := w i u k v ne
    have := monotone g u v e.le r q
    have := monotone g v u e.ge r q
    omega
  intro i u k v e
  have d : stride n ≤ sep (D i) (D k) r q := by
    have := w i u k v (by rintro rfl;omega)
    have := monotone g u v e.le r q
    unfold sep;omega
  have ge (j : Fin (n+1)) (b : Bool) : 2≤sep (D i) (D k) j b := by
    by_contra! z
    have f := (spread a g u v e.le r q).1
    have h := (spread a g u v e.le j b).2
    have b1 := ((g.1.1 k v).2 r).1.1
    have b2 := ((g.1.1 k v).2 j).1.2
    have l : 2^(D k).h j * 32 ≤ 2^(D k).h r * stride n := by
      rw [stride,← pow_add,show 32=2^5 by decide,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold width base; omega)
    have z1 := Nat.mul_le_mul_left (8*2^(D k).h j) (by omega : sep (D i) (D k) j b+1≤2)
    have z2 := Nat.mul_le_mul_left (2^(D k).h r)
      (by unfold stride;rw [pow_add]; have := Nat.two_pow_pos (width n);omega : 32≤stride n)
    linarith only [f,h,z1,z2,l,Nat.mul_le_mul_left (2^(D k).h r) d,Nat.two_pow_pos ((D k).h r)]
  intro j h b c
  refine ⟨ge j b,?_⟩
  linarith only [(spread a g u v e.le j b).1,(spread a g u v e.le h c).2,
    Nat.mul_le_mul_left (2^(D k).h j) (ge j b),Nat.mul_le_mul_left (2^(D k).h h) (ge h c)]
#print axioms loose
end
end StripLoose
