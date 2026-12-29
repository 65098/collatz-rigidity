-- Lean 4.19 / 4.30.0-rc2. Independent of any analytic synchronization bound.
import SummitRuns
import SummitTriple
namespace SummitRunCount
open SummitRuns CrossScale Clock24 GuardSummit StableEntry FloorRoot
open PrimitiveRoots FloorUnion OddCharge WordCover Classical

def F (s d i : Nat) := run (peak (Index s i)) d
def Keep (s d N : Nat) (A : Nat → Nat) (i : Nat) :=
  ∀ j<N, F s d j=F s d i → A i≤A j

theorem uniq {s i j : Nat} (e : peak (Index s i)=peak (Index s j)) : i=j := by
  have p (i j : Nat) (l : i<j) : peak (Index s i)≠peak (Index s j) :=
    SummitTripleLocal.distinct (by unfold Index;omega)
  rcases Nat.lt_trichotomy i j with r|r|r
  · exact False.elim (p _ _ r e)
  · exact r
  · exact False.elim (p _ _ r e.symm)

theorem two (s d N : Nat) (l : 2*d≤s) (A : Nat → Nat)
    (g : ∀ i<N, Family (A i) (Index s i)) (w : Nat) :
    tally (fun i => Keep s d N A i ∧ F s d i=w) N≤2 := by
  let P := fun i => Keep s d N A i ∧ F s d i=w
  by_cases h : ∃ t i, i<N ∧ P i ∧ run (A i) t=peak (Index s i)
  · obtain ⟨t,⟨i,o,f,p⟩,m⟩ := least h
    have late (j : Nat) (r : j<N) (q : P j) (ne : i≠j) :
        ∃ u, t+d≤u ∧ run (A i) u=peak (Index s j) ∧ run (A i) (u+d)=w := by
      have eq : A i=A j := Nat.le_antisymm (f.1 _ r (q.2.trans f.2.symm))
        (q.1 _ o (f.2.trans q.2.symm))
      obtain ⟨u,b⟩ := (g j r).2.2.2.2.2.2.1
      have a := m u ⟨j,r,q,b⟩
      rw [←eq] at b
      change run (A i) u=peak (Index s j) at b
      have nn : t≠u := by
        intro y;apply ne;apply uniq (s:=s);rw [← p,← b,y]
      have z := SummitPacking.distance (by omega : t<u) (n:=Index s i) (m:=Index s j) p b
      unfold Index at z
      exact ⟨u,by omega,b,by rw [shifted,b];exact q.2⟩
    apply cover _ (fun v j => P j ∧ (if i=j then v=0 else v=1))
    · intro j r q
      by_cases ne : i=j
      · exact ⟨0,by decide,q,by simp [ne]⟩
      · exact ⟨1,by decide,q,by simp [ne]⟩
    · intro v _ j r k a bj bk
      obtain ⟨sj,q⟩ := bj
      obtain ⟨sk,b⟩ := bk
      by_cases u : i=j
      · split at b <;> split at q <;> omega
      by_cases y : i=k
      · split at b <;> split at q <;> omega
      obtain ⟨j0,hj,ej,zj⟩ := late j r sj u
      obtain ⟨k0,hk,ek,zk⟩ := late k a sk y
      have z : run (A i) (t+d)=w := by rw [shifted,p];exact f.2
      have e := SummitTripleLocal.cancel hj hk (z.trans zj.symm) (zj.trans zk.symm)
      exact uniq (s:=s) (ej.symm.trans (e.trans ek))
  · have no (i : Nat) (r : i<N) (p : P i) : False := by
      obtain ⟨u,e⟩ := (g i r).2.2.2.2.2.2.1
      exact h ⟨u,i,r,p,e⟩
    apply cover _ (fun _ i => P i)
    · exact fun i r p => False.elim (no i r p)
    · exact fun _ _ i r _ _ p _ => False.elim (no i r p)

theorem counted (s d N : Nat) (l : 2*d≤s) (A : Nat → Nat)
    (g : ∀ i<N, Family (A i) (Index s i)) :
    tally (Keep s d N A) N ≤ 2*tally (fun i => i=0 ∨ F s d (i-1)≠F s d i) N := by
  apply sumCover _ _ (fun j i => Keep s d N A i ∧ F s d i=F s d j)
  · intro i r p
    obtain ⟨j,u,f⟩ := least (P:=fun j => F s d j=F s d i) ⟨i,rfl⟩
    have h := f i rfl
    refine ⟨j,by omega,?_,p,u.symm⟩
    by_cases z : j=0
    · exact .inl z
    · exact .inr fun e => Nat.not_le_of_gt (by omega : j-1<j) (f _ (e.trans u))
  · exact fun j _ _ => two s d N l A g _

theorem bound (s d N : Nat) (l : 2*d≤s) (o : s%2=1) (r : 2≤d)
    (A : Nat → Nat) (g : ∀ i<N, Family (A i) (Index s i)) :
    tally (Keep s d N A) N ≤ 2*tally (Miss s d) N := by
  apply Nat.le_trans (counted s d N l A g)
  apply Nat.mul_le_mul_left
  unfold tally
  apply HubVariance.mono
  intro i _
  by_cases m : i=0 ∨ F s d (i-1)≠F s d i
  · have v : Miss s d i := by
      by_cases t : i=0
      · exact .inl t
      · right;intro a
        have y := reduce (by unfold Index;omega : Index s (i-1)%2=1) r a
        unfold Edge at y
        rw [show Index s (i-1)+2=Index s i by unfold Index;omega] at y
        exact (m.resolve_left t) y
    simp [bit,m,v]
  · simp [bit,m]

-- A failed Keep gives the two actual clocks immediately, with no period bound.
theorem fail {s d N i : Nat} {A : Nat → Nat} (h : ¬Keep s d N A i) :
    ∃ j<N, A j<A i ∧ ∀ u v, run (A i) u=peak (Index s i) →
      run (A j) v=peak (Index s j) → run (A j) (v+d)=run (A i) (u+d) := by
  apply Classical.byContradiction
  intro p
  apply h
  intro j r e
  apply Nat.le_of_not_gt
  intro a
  exact p ⟨j,r,a,fun u v x y => by rw [shifted,shifted (A i),x,y];exact e⟩

theorem guard {s d N i : Nat} {A : Nat → Nat} (g : ∀ i<N, Family (A i) (Index s i))
    (l : i<N) (h : Guard (A i) (A i)) : Keep s d N A i := by
  intro j r e
  obtain ⟨u,x⟩ := (g i l).2.2.2.2.2.2.1
  obtain ⟨v,y⟩ := (g j r).2.2.2.2.2.2.1
  exact h (u+d) _ (v+d) (g j r).2.1 (by rw [shifted,shifted (A i),x,y];exact e)
#print axioms two
#print axioms counted
#print axioms bound
#print axioms fail
#print axioms guard
end SummitRunCount
