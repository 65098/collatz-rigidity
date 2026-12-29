import FloorUnion
import AncestorPressure
import ForkCollision

namespace AncestorExit
open CrossScale Clock24 AncestorPressure ForkCollision

/-- A least ancestor of a ternary unit has a nearby unit on its path. -/
theorem nearby {v a i : Nat} (unit : v%3≠0) (pos : 0<a)
    (floor : FloorAt v a) (path : run a i=v) :
    ∃ u j, u%3≠0 ∧ run u j=v ∧ 3*u≤5*a ∧ 2*u≤3*a+1 := by
  by_cases h : a%3=0
  · cases i with
    | zero => rw [run] at path; omega
    | succ i =>
      have e : run (T a) i=v := by
        rw [Nat.add_comm i 1,shifted] at path
        exact path
      have q := floor _ _ e
      refine ⟨T a,i,?_,e,?_,?_⟩ <;> unfold T at * <;> split at q <;> split <;> omega
  · exact ⟨a,i,h,path,by omega,by omega⟩

/-- Integer-scaled transfer. The lower bound on unit ancestors is an input. -/
theorem transfer {v a i c w : Nat} (unit : v%3≠0) (pos : 0<a)
    (floor : FloorAt v a) (path : run a i=v)
    (lower : ∀ u j, u%3≠0 → run u j=v → c≤u*w) :
    3*c≤5*a*w ∧ 2*c≤(3*a+1)*w := by
  obtain ⟨u,j,h,e,r,t⟩ := nearby unit pos floor path
  have q := lower u j h e
  constructor
  · rw [Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left 3 q)
      (by rw [← Nat.mul_assoc,← Nat.mul_assoc];exact Nat.mul_le_mul_right _ r)
  · exact Nat.le_trans (Nat.mul_le_mul_left 2 q)
      (by rw [← Nat.mul_assoc];exact Nat.mul_le_mul_right _ t)

/-- A meeting before a shared first exit locks both clocks and forces the gap bound. -/
theorem exitGap {x y H n i j M : Nat} (p : ExitAt x H n) (q : ExitAt y H n)
    (a : i≤n) (b : j≤n) (meet : run x i=run y j) (k : odds x n=odds y n)
    (high : ∀ t<i, ChargeLanding.active x t → M<run x t) :
    i=j ∧ odds x i=odds y j ∧ (3*M+4)*y ≤ (3*M+4)*x + odds x i*y := by
  have h := aligned p q a b meet
  subst j
  have r := clockAt a meet k
  exact ⟨rfl,r,separation meet r high⟩

/-- A list carrying at least 1/R of its group's mass needs enough cells.
The cap is required for this group, not just after summing all groups. -/
theorem listLower (f : Nat → Nat) (m R S C P : Nat) (p : 0<P)
    (share : P ≤ R * OddCharge.bill f m)
    (cap : ∀ i<m, S*f i ≤ C*P) : S ≤ R*m*C := by
  have u (n : Nat) (h : n≤m) : S*OddCharge.bill f n ≤ n*(C*P) := by
    induction n with
    | zero => simp [OddCharge.bill]
    | succ n ih =>
      rw [OddCharge.bill,Nat.mul_add,Nat.succ_mul]
      exact Nat.add_le_add (ih (by omega)) (cap n h)
  apply Nat.le_of_mul_le_mul_right _ p
  apply Nat.le_trans (Nat.mul_le_mul_left S share)
  rw [Nat.mul_left_comm S R,Nat.mul_assoc (R*m),Nat.mul_assoc R m]
  exact Nat.mul_le_mul_left _ (u m (Nat.le_refl _))

theorem belowUnit {Y v : Nat} (unit : v%3≠0) (h : FloorUnion.Below Y v) :
    ∃ u j, u%3≠0 ∧ run u j=v ∧ 3*u<5*Y ∧ 2*u<3*Y+1 := by
  obtain ⟨a,l,i,e,f⟩ := FloorUnion.selectFirst h
  have p : 0<a := by
    apply Classical.byContradiction
    intro z
    have g : a=0 := by omega
    have q (n : Nat) : run 0 n=0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [run,ih];rfl
    rw [g,q] at e
    omega
  have floor : FloorAt v a := fun y j r => f.1 y j (r.trans e.symm)
  obtain ⟨u,j,t,r,b,c⟩ := nearby unit p floor e
  exact ⟨u,j,t,r,by omega,by omega⟩

end AncestorExit
