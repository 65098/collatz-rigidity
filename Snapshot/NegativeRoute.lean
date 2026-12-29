import SpineRecord
import ClockSection
namespace NegativeRoute
open CrossScale Clock24 ChargeLanding SpineShift FirstClock PortalUnion

-- k is the length to the cut. j counts rotations (zero at the original source).
def Node (x y b k s t j : Nat) :=
  run y k=b ∧ odds y k+j=s ∧ Fresh x b s t

theorem joined {x y b k s t j : Nat} (p : Node x y b k s t j) :
    run y (k+t)=run x t ∧ odds y (k+t)+j=odds x t := by
  rw [shifted,splitOdds,p.1]
  have a := p.2.2.1.2
  have c := p.2.1
  exact ⟨p.2.2.1.1,by omega⟩

-- Even if the first ports and their times were chosen independently.
theorem collision {x y v b c k l s r t u j a i : Nat}
    (free : ∀ m n, run x m=run x n → m=n)
    (p : Node x y b k s t j) (q : Node x v c l r u a) (e : run y i=v) :
    k=i+l ∧ j+odds y i=a ∧ b=c ∧ s=r ∧ t=u := by
  have z := joined q
  rw [← e,← shifted] at z
  obtain ⟨d,f⟩ := SpineShift.lock free (joined p).1 z.1
  rw [splitOdds y i] at f
  have o := (joined p).2
  have eq : k=i+l := by omega
  have h : b=c := by rw [← p.1,eq,shifted,e,q.1]
  subst c
  have A := p.2.2
  have B := q.2.2
  have et : t=u := by
    rcases Nat.lt_trichotomy t u with lt|same|gt
    · exact False.elim (B.2 _ lt A.1.1)
    · exact same
    · exact False.elim (A.2 _ gt B.1.1)
  subst u
  have h1 := A.1.2
  have h2 := B.1.2
  exact ⟨eq,by omega,rfl,by omega,rfl⟩

theorem rotate {x y v b k s t j L l : Nat} (p : Node x y b k s t j)
    (a : WordCover.EqWord L (2*y) (2*y+1))
    (c : WordCover.EqWord L (3*y+2) (2^l*v)) (d : L≤k) (e : l≤k) :
    Node x v b (k-l) s t (j+1) := by
  obtain ⟨⟨g,f⟩,o⟩ := edge (show Arr b y k (odds y k) from ⟨p.1,rfl⟩) a c d e
  have h := p.2.1
  exact ⟨g,by omega,p.2.2⟩

-- A sparse set of rotation dates makes the images an antichain.
-- A,B are the accumulated dyadic shifts. Rounding costs at most 2.
theorem separated {x y v b c k l s r t u j a i A B W : Nat}
    (free : ∀ m n, run x m=run x n → m=n)
    (p : Node x y b k s t j) (q : Node x v c l r u a)
    (odd : y%2=1)
    (window : b=c → k+A≤l+B+W)
    (rounding : j<a → 5*B+8*j≤5*A+8*a+10)
    (gap : j<a → j+10*(W+2)≤a)
    (typical : 10*(W+2)≤i → 9*odds y i < 5*i)
    (e : run y i=v) : i=0 := by
  obtain ⟨d,f,g,_,_⟩ := collision free p q e
  cases i with
  | zero => rfl
  | succ i =>
    have z (n : Nat) : 0<odds y (n+1) ∧ odds y (n+1)≤n+1 := by
      induction n with
      | zero => simp [odds,run,odd]
      | succ n ih => rw [odds]; omega
    have := z i
    have h : j<a := by omega
    have := gap h
    have := rounding h
    have := window g
    have := typical (by omega)
    omega

-- A record need not be chosen independently of the cut.
theorem splitRecord {x y b z d s t n j : Nat}
    (p : Node x y b d s t j) (e : run b n=z) (u : n<t) :
    Via x b z s t n ∧ run y (d+n)=z ∧ odds y (d+n)+j=s+odds b n := by
  rw [shifted,splitOdds,p.1]
  have := p.2.1
  exact ⟨⟨p.2.2,u,e⟩,e,by omega⟩

#print axioms collision
#print axioms rotate
#print axioms separated
#print axioms splitRecord
end NegativeRoute
