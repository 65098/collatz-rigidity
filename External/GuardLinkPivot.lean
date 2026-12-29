-- Lean 4.30.0-rc2. Global compatibility controlled by the designated rows, without deleting them.
import GuardLinkRect
import StripRectRows
namespace GuardLinkPivot
open GuardDualTable GuardLinkRect ForestLateTable StripTriStamp StripTriGraph StripBucketJoint
open StripRectRows StripGateBridge StripTriNetwork StripRectThrough Finset Classical
noncomputable section
variable {n : ℕ} {S T : Finset ℕ} {D E : ℕ → Data n}
def block (X : Data n) (j : Fin (n+1)) (d : ℕ) := hi X j/2^(precision n-d)
theorem constant (a : 5000≤n) (g : Kept S D) {i m} (u : i∈S) (v : m∈S)
    (j : Fin (n+1)) {d} (l : d≤(D i).h j+1-GuardPackShape.base n) :
    block (D i) j d=block (D m) j d := by
  have s := ok (source g u)
  have k := (g.1.1.1.1.2.1 i u m v j).1
  have y := (tune a (s.2 j).1).1
  have r := room a (s.2 j).1
  have b : free n ((D i).h j)≤precision n-d := by
    unfold free at *
    have z := (s.2 j).1.1
    unfold GuardPackShape.base at *
    unfold StripGatePixel.valid StripGateClock.span at y
    omega
  have p : hi (D i) j/2^free n ((D i).h j)=hi (D m) j/2^free n ((D i).h j) := by
    rw [head a s,k,head a (ok (source g v)),(g.1.1.1.2 i u m v).1]
  have e := congrArg (fun x => x/2^(precision n-d-free n ((D i).h j))) p
  dsimp only at e
  rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,← pow_add,Nat.add_sub_of_le b] at e
  exact e
theorem recoverEq {X Y : Data n} {j k} (a : 5000≤n) (x : Ok X) (y : Ok Y)
    (b : X.h j=Y.h k) (t : tag X j=tag Y k) :
    (X.z j=Y.z k ∨ X.v j=Y.v k) ↔ hi X j=hi Y k := by
  constructor
  · rintro (e|e)
    · rw [← (recover a x j).1,← (recover a y k).1,b,t,e]
    rw [← (recover a x j).2,← (recover a y k).2,b,t,e]
  exact fun e => Or.inl (determine a x y b t e).1
theorem equivalence (a : 5000≤n) (g : Kept S D) (f : Kept T E)
    {i m o p} (u : i∈S) (v : m∈S) (w : o∈T) (z : p∈T)
    {j k J K : Fin (n+1)} (h : (D i).h k<(D i).h j)
    (x : (D i).h j=(E o).h J) (y : (D i).h k=(E o).h K)
    (t : tag (D i) j=tag (E o) J) (r : tag (D i) k=tag (E o) K)
    (base : (D i).z k=(E o).z K ∨ (D i).v k=(E o).v K)
    (hit : (D m).z k=(E p).z K ∨ (D m).v k=(E p).v K) :
    ((D i).z j=(E o).z J ∨ (D i).v j=(E o).v J) ↔
    ((D m).z j=(E p).z J ∨ (D m).v j=(E p).v J) := by
  have X := ok (source g u)
  have Y := ok (source f w)
  have P := ok (source g v)
  have Q := ok (source f z)
  have b := g.1.1.1.1.2.1 i u m v
  have c := f.1.1.1.1.2.1 o w p z
  have l := g.2.2.1 i u m v
  have e := f.2.2.1 o w p z
  have H := (recoverEq a X Y y r).mp base
  have I := (recoverEq a P Q ((b k).1.symm.trans (y.trans (c K).1))
    ((l k).symm.trans (r.trans (e K)))).mp hit
  rw [recoverEq a X Y x t,recoverEq a P Q ((b j).1.symm.trans (x.trans (c J).1))
    ((l j).symm.trans (t.trans (e J)))]
  let d := (D i).h j-(D i).h k
  let N := 2^(precision n-d)
  have aa : hi (D i) j%N=hi (E o) J%N := by
    unfold N d
    rw [overlap a X h,H,x,y,overlap a Y (by omega : (E o).h K<(E o).h J)]
  have bb : hi (D m) j%N=hi (E p) J%N := by
    have b1 := (b j).1
    have b2 := (b k).1
    have c1 := (c J).1
    have c2 := (c K).1
    unfold N d
    rw [b1,b2,overlap a P (by omega : (D m).h k<(D m).h j),I,
      show (D m).h j=(E p).h J by omega,show (D m).h k=(E p).h K by omega,
      overlap a Q (by omega : (E p).h K<(E p).h J)]
  have h1 := (X.2 k).1.1
  have A : hi (D i) j/N=hi (D m) j/N :=
    constant a g u v j (d:=d) (by unfold d GuardPackShape.base;omega)
  have B : hi (E o) J/N=hi (E p) J/N :=
    constant a f w z J (d:=d) (by unfold d GuardPackShape.base;omega)
  constructor
  · intro q
    have m := Nat.mod_add_div (hi (D m) j) N
    rw [bb,← A,q,B,Nat.mod_add_div] at m
    exact m.symm
  intro q
  have s := Nat.mod_add_div (hi (D i) j) N
  rw [aa,A,q,← B,Nat.mod_add_div] at s
  exact s.symm
#print axioms equivalence
end
end GuardLinkPivot
