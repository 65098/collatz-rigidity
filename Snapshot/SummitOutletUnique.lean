-- Lean 4.19 / 4.30-rc2. Adapts the standalone SummitDistinct.later argument.
import SummitOutlet
namespace SummitOutlet
open CrossScale Clock24 FloorRoot GuardSummit

theorem terminal {a n r d i j : Nat} (hn : 4*d≤3*n) (g : Family a r)
    (p : run a i=3^n-1) (q : run a j=3^r-1) (h : Falls a n d) : j≤i := by
  apply Nat.le_of_not_gt
  intro l
  obtain ⟨y,b,v,u,e⟩ := h
  have gap := SummitPacking.distance l p q
  have k : run y (u+(j-(i+d)))=3^r-1 := by
    rw [shifted,e,←p,←shifted,←shifted,← Nat.add_assoc,Nat.add_sub_of_le (by omega),q]
  exact Nat.not_le_of_gt b (g.2.2.2.2.2.2.2 _ v ⟨_,k⟩)

theorem unique {a b n r d e : Nat} (f : Family a n) (g : Family b r)
    (hn : 4*d≤3*n) (hr : 4*e≤3*r) (h : Falls a n d) (w : Falls b r e)
    (eq : a=b) : n=r := by
  subst b
  obtain ⟨i,p⟩ := f.2.2.2.2.2.2.1
  obtain ⟨j,q⟩ := g.2.2.2.2.2.2.1
  have same := Nat.le_antisymm (terminal hr f q p w) (terminal hn g p q h)
  subst j
  exact (SummitPacking.window (D:=0) (by omega) (by omega) (Nat.le_refl i)
    (by omega) (Nat.le_refl i) (by omega) p q).2

open SummitSixLoss
theorem separate {a b n r k l : Nat} (x : Group k n) (y : Group l r)
    (f : Family a n) (g : Family b r) (h : Falls a n 34) (w : Falls b r 34)
    (eq : a=b) : k=l ∧ n=r := by
  obtain ⟨i,u,z⟩ := x
  obtain ⟨j,v,t⟩ := y
  unfold SummitSix.idx at z t
  have := unique f g (by omega) (by omega) h w eq
  omega
#print axioms separate
end SummitOutlet
