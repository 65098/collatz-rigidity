-- Lean 4.19 / 4.30-rc2. Uses LastOdd and PairTrace.First.
import LastOdd
import PairTrace
namespace PortCross
open LastOdd PairTrace CrossScale Clock24 FloorRoot

theorem forward {x y z : Nat} (p : Hits y x) (q : Hits z y) : Hits z x := by
  obtain ⟨i,e⟩ := p
  obtain ⟨j,u⟩ := q
  exact ⟨i+j,by rw [shifted,e,u]⟩

theorem extend {x y t : Nat} (p : Hits (run x t) y) (s : Nat) (l : t≤s) :
    Hits (run x s) y :=
  forward p ⟨s-t,by rw [← shifted,Nat.add_sub_of_le l]⟩

theorem firstPair {a x y j k b c n m : Nat} (f : Free a) (l : j<k)
    (p : At a x n j b) (q : At a y m k c) :
    First x y (n-j) ∧ First y x (m-j) ∧
    run x (n-j)=2^j*a ∧ run y (m-j)=2^j*a := by
  have s := (path p).2 j (Nat.le_refl _)
  have t := (path q).2 j (Nat.le_of_lt l)
  have u := (path q).2 (j+1) l
  have d : ¬Hits b y := by
    intro h
    obtain ⟨r,e,_⟩ := q.2
    have := (disjoint f p.1 q.1 h ⟨r,e⟩).1
    omega
  obtain ⟨i,e,r⟩ := p.2
  have w : ¬Hits (2^(j+1)*a) x := by
    rintro ⟨v,g⟩
    have z : run x (v+(j+1))=a := by rw [shifted,g,PrimitiveRoots.halve]
    have h := uniqueTime f z (path p).1
    rw [show v=i by omega,e,Nat.pow_succ,Nat.mul_right_comm] at g
    have := p.1.1
    omega
  refine ⟨⟨⟨m-j,t.trans s.symm⟩,?_⟩,⟨⟨n-j,s.trans t.symm⟩,?_⟩,s,t⟩
  · intro v h g
    have y0 := extend g i (by omega)
    rw [e] at y0
    exact d y0
  · intro v h g
    have x0 := extend g (m-(j+1)) (by omega)
    rw [u] at x0
    exact w x0

-- Direct hook for the density interface: only Hits on each side is needed.
theorem sources {a x y j k b c : Nat} (f : Free a) (l : j<k)
    (p : Port a j b) (q : Port a k c) (h : Hits b x) (g : Hits c y) :
    ∃ n m, At a x n j b ∧ At a y m k c ∧
      First x y (n-j) ∧ First y x (m-j) ∧
      run x (n-j)=2^j*a ∧ run y (m-j)=2^j*a := by
  obtain ⟨n,v⟩ := lift p h
  obtain ⟨m,u⟩ := lift q g
  exact ⟨n,m,v,u,firstPair f l v u⟩
#print axioms sources
end PortCross
