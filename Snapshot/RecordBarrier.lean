import GateTest
namespace RecordBarrier
open CrossScale Clock24 LandingLift CutCollision GateTest

def Bottom (x a : Nat) := (∃ i, run x i=a) ∧ ∀ j, a≤run x j
def Unbounded (x : Nat) := ∀ M, ∃ i, M<run x i
def Meet (x y : Nat) := ∃ i j, run x i=run y j
def Invisible (x y : Nat) := Meet x y ∧ ∀ B, ¬ Same B x y

theorem pull {x a : Nat} (p : Hits a x a) (h : ¬ Drops a) : Bottom x a := by
  obtain ⟨i,e,_,g⟩ := p
  refine ⟨⟨i,e⟩,?_⟩
  intro j
  by_cases t : j<i
  · exact Nat.le_of_lt (g j t)
  rw [show j=i+(j-i) by omega,shifted,e]
  exact Nat.le_of_not_gt (fun t => h ⟨_,t⟩)

theorem separate {x y a b : Nat} (p : Bottom x a) (q : Bottom y b)
    (lt : a<b) : ∀ B, ¬ Same B x y := by
  intro B r
  obtain ⟨c,_,⟨j,s⟩,g⟩ := (commonMin x y).mp ⟨B,r⟩
  obtain ⟨i,e⟩ := p.1
  have t := q.2 j
  have := (g i).1
  omega

theorem barrier {a b : Nat} (lo : a<b) (p : ¬ Drops a) (q : ¬ Drops b)
    (e : Meet a b) :
    ∀ x y, Hits a x a → Hits b y b → Invisible x y := by
  intro x y u v
  have l := separate (pull u p) (pull v q) lo
  obtain ⟨i,g,_⟩ := u
  obtain ⟨j,h,_⟩ := v
  obtain ⟨k,r,t⟩ := e
  exact ⟨⟨i+k,j+r,by rw [shifted,shifted y,g,h,t]⟩,l⟩

theorem escape {x : Nat} (e : Unbounded x) (H : Nat) :
    ∃ i, ∀ j≥i, H<run x j := by
  have inject (a b : Nat) (lt : a<b) (same : run x a=run x b) : False := by
    have cap (k : Nat) : ∃ M, ∀ i<k, run x i≤M := by
      induction k with
      | zero => exact ⟨0,by intro;omega⟩
      | succ k ih =>
        obtain ⟨M,g⟩ := ih
        refine ⟨M+run x k,?_⟩
        intro i hi
        by_cases h : i=k
        · rw [h];omega
        have := g i (by omega)
        omega
    obtain ⟨M,g⟩ := cap b
    have all (i : Nat) : run x i≤M := by
      induction i using Nat.strongRecOn with
      | ind n ih =>
        by_cases h : n<b
        · exact g _ h
        have v := ih (a+(n-b)) (by omega)
        rw [shifted,same,← shifted, Nat.add_sub_of_le (by omega : b≤n)] at v
        exact v
    obtain ⟨i,h⟩ := e M
    have := all i
    omega
  have aux (n : Nat) : ∃ i, ∀ j≥i, n≤run x j := by
    induction n with
    | zero => exact ⟨0,by intro;omega⟩
    | succ n ih =>
      obtain ⟨i,h⟩ := ih
      by_cases l : ∃ k≥i, run x k=n
      · obtain ⟨k,t,w⟩ := l
        refine ⟨k+1,?_⟩
        intro j hj
        have p := h j (by omega)
        have z : run x j ≠ n := fun v => inject k j hj (w.trans v.symm)
        omega
      refine ⟨i,?_⟩
      intro j hj
      have p := h j hj
      have z : run x j ≠ n := fun v => l ⟨j,hj,v⟩
      omega
  exact aux (H+1)

theorem highRecord {x : Nat} (u : x%3≠0) (e : Unbounded x) (H : Nat) :
    ∃ a, H<a ∧ a%3≠0 ∧ ¬Drops a ∧ ∃ i, run x i=a := by
  obtain ⟨i,h⟩ := escape e H
  have g := (commonMin (run x i) (run x i)).mp
    ⟨run x i,_,start (Nat.le_refl _),start (Nat.le_refl _)⟩
  obtain ⟨a,⟨j,p⟩,_,m⟩ := g
  have t : run x (i+j)=a := by rw [shifted,p]
  refine ⟨a,by rw [← t];exact h _ (by omega),by rw [← t];exact unit _ _ u,?_,i+j,t⟩
  rintro ⟨s,d⟩
  have v := (m (j+s)).1
  rw [shifted,p] at v
  omega

theorem towers {x : Nat} (u : x%3≠0) (e : Unbounded x) (H : Nat) :
    ∃ a b, H<a ∧ a<b ∧ a%3≠0 ∧ b%3≠0 ∧
      ∀ y z, Hits a y a → Hits b z b → Invisible y z := by
  obtain ⟨a,ha,ua,p,i,f⟩ := highRecord u e H
  obtain ⟨b,hb,ub,q,j,g⟩ := highRecord u e a
  refine ⟨a,b,ha,hb,ua,ub,barrier hb p q ?_⟩
  exact ⟨j,i,by rw [← f,← g,← shifted,← shifted,Nat.add_comm]⟩
#print axioms towers
end RecordBarrier
