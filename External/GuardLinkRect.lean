-- Lean 4.30.0-rc2. No deletion of prescribed witness rows in a complete through-rectangle.
import StripRectThrough
import GuardLinkOverlap
namespace GuardLinkRect
open GuardDualTable GuardDualFuture GuardDualPass StripRectThrough StripTriGraph
open ForestLateTable ForestLateJoint ForestLateScale ForestGateFamily ForestTriUnique
open Finset Classical GateTest FloorVisits CrossScale
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ}
def Protected (n z v : ℕ) :=
  Converges z ∧ ¬Converges v ∧
  (∀ t≤last n,¬Near (2^cut n t) (2^t) z v) ∧
  (∀ t≤96*height n/100,∀ u≤96*height n/100,
    run z t+2^(height n/300)<run v u ∨ run v u+2^(height n/300)<run z t) ∧
  ∀ t≤last n,∀ B x y m u, Landing B z x m → Landing B v y u →
    0<m → 0<u → m≤2^t → u≤2^t → 2^(cut n t)*max m u≤B →
    Converges x ∧ ¬Converges y ∧
    (B<2^(cut n t+1)*(x-y) ∨ B<2^(cut n t+1)*(y-x))
theorem row {S : Finset ℕ} {D : ℕ → Data n} {i} (a : 2^128≤n)
    (g : Kept S D) (u : i∈S) (h : (D i).h k+9≤(D i).h j) :
    Protected n ((D i).z j) ((D i).v k) := by
  have d := ok (source g u)
  obtain ⟨f,b⟩ := g.2.1 i u
  exact ⟨((d.2 j).2.2.2.2.2.2).1,((d.2 k).2.2.2.2.2.2).2,
    fun t p => f t p j k h,fun _ p _ q => ForestLateFree.distance a d f h p q,b j k h⟩

theorem allCells (a : 2^128≤n) (d : Ok F) (w : Box F j r k L R)
    (p : F.h k+9≤F.h r) (q : F.h r+9≤F.h j) {z v} (x : z∈L) (y : v∈R) :
    Protected n z v ∧ Protected n z (F.v r) ∧ Protected n (F.z r) v := by
  obtain ⟨W,D,g,i,u,J,M,K,h,b,l,c,e⟩ := StripRectThrough.lift w x y
  have t := g.1.1.1
  obtain ⟨s,m⟩ := middle (by omega : 5000≤n) (ok (source t u)) d b c
  obtain ⟨X,Y⟩ := Prod.mk.inj e
  rw [← X,← Y,← s,← m]
  exact ⟨row a t u (by omega),row a t u (by omega),row a t u (by omega)⟩

def Witness (F : Data n) (j r k : Fin (n+1)) (L R : Finset ℕ)
    (D : Data n) (x y z : Fin (n+1)) :=
  Ok D ∧ D.h x=F.h j ∧ D.h y=F.h r ∧ D.h z=F.h k ∧
    code D x y z=code F j r k ∧ D.z x∈L ∧ D.v z∈R

theorem prescribed (a : 2^128≤n) (d : Ok F) (w : Box F j r k L R)
    (p : F.h k+9≤F.h r) (q : F.h r+9≤F.h j)
    {D E : Data n} {x y z X Y Z : Fin (n+1)}
    (u : Witness F j r k L R D x y z) (v : Witness F j r k L R E X Y Z) :
    Protected n (D.z x) (E.v Z) ∧ Protected n (D.z x) (E.v Y) ∧
    Protected n (D.z y) (E.v Z) := by
  obtain ⟨o,_,h,_,c,l,_⟩ := u
  obtain ⟨s,_,b,_,e,_,t⟩ := v
  rw [(middle (by omega : 5000≤n) s d b e).2,(middle (by omega : 5000≤n) o d h c).1]
  exact allCells a d w p q l t
theorem base (d : Ok F) (w : Box F j r k L R) : Witness F j r k L R F j r k :=
  ⟨d,rfl,rfl,rfl,rfl,w.1,w.2.1⟩
theorem extend (w : Box F j r k L R) {z v} (x : z∈L) (y : v∈R) :
    ∃ (W : Finset ℕ) (E : ℕ → Data n), ready W E ∧
      ∃ i∈W, ∃ J M K, Witness F j r k L R (E i) J M K ∧
        (E i).z J=z ∧ (E i).v K=v ∧ Box (E i) J M K L R := by
  obtain ⟨W,D,g,i,u,J,M,K,h,b,l,c,e,t,r0⟩ := sameCells w x y
  exact ⟨W,D,g,i,u,J,M,K,⟨ok (source g.1.1.1 u),h,b,l,c,e.symm ▸ x,t.symm ▸ y⟩,e,t,r0⟩
#print axioms prescribed
#print axioms extend
end
end GuardLinkRect
