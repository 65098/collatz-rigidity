-- Lean 4.19 / 4.30.0-rc2. Different clocks and endpoints are allowed.
import SummitSlice
namespace SummitDistinct
open SummitRuns SummitRunCount SummitResidue CrossScale Clock24 GuardSummit StableEntry FloorRoot
open PrimitiveRoots FloorUnion OddCharge WordCover Classical GuardSwitch

def Drop (a n d : Nat) := ∃ y, y<a ∧ y%3≠0 ∧ Hits (run (peak n) d) y

theorem drops {s d N i : Nat} {A : Nat → Nat} (g : ∀ j<N, Family (A j) (Index s j))
    (h : ¬Keep s d N A i) : Drop (A i) (Index s i) d := by
  apply Classical.byContradiction
  intro no
  apply h
  intro j b e
  apply Nat.le_of_not_gt
  intro p
  obtain ⟨v,w⟩ := (g j b).2.2.2.2.2.2.1
  exact no ⟨A j,p,(g j b).2.1,v+d,by rw [shifted,w]; exact e⟩

theorem later {a n r d u w : Nat} (hn : 4*d≤3*n) (g : Family a r)
    (p : run a u=peak n) (q : run a w=peak r) (h : Drop a n d) : ¬u<w := by
  intro l
  obtain ⟨y,b,v,i,e⟩ := h
  have z := SummitPacking.distance (n:=n) (m:=r) l p q
  have k : run y (i+(w-(u+d)))=peak r := by
    rw [shifted,e,←p,←shifted,←shifted,← Nat.add_assoc,Nat.add_sub_of_le (by omega),q]
  exact Nat.not_le_of_gt b (g.2.2.2.2.2.2.2 _ v ⟨_,k⟩)

theorem distinct {a b n r d e : Nat} (f : Family a n) (g : Family b r) (ne : n≠r)
    (hn : 4*d≤3*n) (hr : 4*e≤3*r) (h : Drop a n d) (j : Drop b r e) : a≠b := by
  intro eq
  subst b
  obtain ⟨u,p⟩ := f.2.2.2.2.2.2.1
  obtain ⟨w,q⟩ := g.2.2.2.2.2.2.1
  have t := later hn g p q h
  have k := later hr f q p j
  rw [show w=u by omega] at q
  rcases Nat.lt_or_gt_of_ne ne with v|v
  · exact SummitTripleLocal.distinct v (p.symm.trans q)
  · exact SummitTripleLocal.distinct v (q.symm.trans p)

theorem failClock {a n d : Nat} (g : Family a n) (h : Drop a n d) :
    ¬Guard a a ∧ ∃ u v y, y<a ∧ y%3≠0 ∧ run a u=peak n ∧
      run y v=run a (u+d) ∧ n<u+d ∧ ¬Check a (max (u+d) v) := by
  obtain ⟨y,b,c,v,e⟩ := h
  obtain ⟨u,p⟩ := g.2.2.2.2.2.2.1
  have q : run y v=run a (u+d) := by rw [shifted,p];exact e
  refine ⟨fun r => Nat.not_le_of_gt b (r _ _ _ c q),u,v,y,b,c,p,q,?_,?_⟩
  · exact Nat.lt_of_not_ge fun l => g.2.2.2.2.2.1 _ l _ b c _ q
  · exact fun r => r _ b c _ (Nat.le_max_right _ _) _ (Nat.le_max_left _ _) q

theorem tie {a b n m d : Nat} (f : Family a n) (g : Family b m)
    (x : ¬Drop a n d) (y : ¬Drop b m d) (e : run (peak n) d=run (peak m) d) : a=b := by
  obtain ⟨u,p⟩ := f.2.2.2.2.2.2.1
  obtain ⟨v,q⟩ := g.2.2.2.2.2.2.1
  exact Nat.le_antisymm (Nat.le_of_not_gt fun l =>
    x ⟨b,l,g.2.1,v+d,by rw [shifted,q];exact e.symm⟩)
    (Nat.le_of_not_gt fun l => y ⟨a,l,f.2.1,u+d,by rw [shifted,p];exact e⟩)

open SummitTripleLocal (idx)
theorem triple (k : Nat) :
    ∃ a n, idx k≤n ∧ n≤idx k+4 ∧ Family a n ∧ Drop a n 16 := by
  have o : idx k%2=1 := by unfold idx;omega
  have h : 32≤idx k := by unfold idx;omega
  obtain ⟨a,f⟩ := summit o (by omega)
  obtain ⟨b,g⟩ := summit (n:=idx k+2) (by omega) (by omega)
  obtain ⟨c,z⟩ := summit (n:=idx k+4) (by omega) (by omega)
  by_cases x : Drop a (idx k) 16
  · exact ⟨a,_,by omega,by omega,f,x⟩
  by_cases y : Drop b (idx k+2) 16
  · exact ⟨b,_,by omega,by omega,g,y⟩
  by_cases w : Drop c (idx k+4) 16
  · exact ⟨c,_,by omega,by omega,z,w⟩
  have p := tie f g x y (SummitTripleLocal.meet k).1
  have q := tie f z x w (SummitTripleLocal.meet k).2
  subst b;subst c
  exact False.elim (SummitTripleLocal.impossible (a:=a) k f.2.2.2.2.2.2.1
    g.2.2.2.2.2.2.1 z.2.2.2.2.2.2.1)

theorem sequence :
    ∃ A E : Nat → Nat, (∀ k, idx k≤E k ∧ E k≤idx k+4 ∧ Family (A k) (E k) ∧
      Drop (A k) (E k) 16) ∧ (∀ i j, i<j → A i≠A j) := by
  let A := fun k => Classical.choose (triple k)
  have z (k : Nat) : ∃ n, idx k≤n ∧ n≤idx k+4 ∧ Family (A k) n ∧ Drop (A k) n 16 :=
    Classical.choose_spec (triple k)
  let E := fun k => Classical.choose (z k)
  have t (k : Nat) : idx k≤E k ∧ E k≤idx k+4 ∧ Family (A k) (E k) ∧ Drop (A k) (E k) 16 :=
    Classical.choose_spec (z k)
  refine ⟨A,E,t,?_⟩
  intro i j l
  obtain ⟨b,c,f,x⟩ := t i
  obtain ⟨u,v,g,y⟩ := t j
  unfold idx at b c u v
  exact distinct f g (by omega) (by omega) (by omega) x y

#print axioms distinct
#print axioms failClock
#print axioms sequence
end SummitDistinct
