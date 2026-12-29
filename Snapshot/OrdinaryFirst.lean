import LandingLift
namespace OrdinaryFirst
open LandingLift CrossScale

def O (x : Nat) := if x%2=0 then x/2 else 3*x+1
def path (x : Nat) : Nat → Nat
  | 0 => x
  | j+1 => path (O x) j

theorem convert (x b j : Nat) (h : path x j=b) (l : b≤8)
    (g : ∀ i<j, 8<path x i) : Hits 8 x b := by
  induction j using Nat.strongRecOn generalizing x with
  | ind j ih =>
    cases j with
    | zero => exact ⟨0,h,l,by intro;omega⟩
    | succ j =>
      have hx : 8<x := g 0 (by omega)
      have p : Hits 8 (T x) b := by
        by_cases a : x%2=0
        · have e : T x=O x := by simp [T,O,a]
          rw [e]
          exact ih j (by omega) _ h (fun i hi => g (i+1) (by omega))
        · have e : T x=O (O x) := by
            have c : O x=3*x+1 := by simp [O,a]
            rw [c];unfold O T;split <;> split <;> omega
          cases j with
          | zero =>
            have m : O x=b := h
            unfold O at m
            split at m <;> omega
          | succ j =>
            rw [e]
            exact ih j (by omega) _ h (fun i hi => g (i+1+1) (by omega))
      obtain ⟨s,e,_,q⟩ := p
      refine ⟨1+s,by rw [Clock24.shifted];exact e,l,?_⟩
      intro i hi
      cases i with
      | zero => exact hx
      | succ i =>
        rw [Nat.add_comm i 1,Clock24.shifted]
        exact q _ (by omega)

def OrdinaryHit (x b : Nat) :=
  ∃ j, path x j=b ∧ b≤8 ∧ ∀ i<j, 8<path x i

theorem same (x b : Nat) : OrdinaryHit x b ↔ Hits 8 x b := by
  constructor
  · rintro ⟨j,h,l,g⟩
    exact convert _ _ _ h l g
  rintro ⟨j,h,l,g⟩
  induction j generalizing x with
  | zero => exact ⟨0,h,l,by intro;omega⟩
  | succ j ih =>
    have hx : 8<x := g 0 (by omega)
    have p : OrdinaryHit (T x) b := by
      apply ih
      · rw [Nat.add_comm j 1,Clock24.shifted] at h
        exact h
      · intro i hi
        have := g (1+i) (by omega)
        rw [Clock24.shifted] at this
        exact this
    obtain ⟨i,e,_,u⟩ := p
    by_cases a : x%2=0
    · have t : T x=O x := by simp [T,O,a]
      rw [t] at e u
      refine ⟨i+1,e,l,?_⟩
      intro v hv
      cases v with
      | zero => exact hx
      | succ v => exact u v (by omega)
    · have c : O x=3*x+1 := by simp [O,a]
      have t : T x=O (O x) := by rw [c];unfold O T;split <;> split <;> omega
      rw [t] at e u
      refine ⟨i+1+1,e,l,?_⟩
      intro v hv
      cases v with
      | zero => exact hx
      | succ v =>
        cases v with
        | zero => change 8<O x;omega
        | succ v => exact u v (by omega)
#print axioms same
end OrdinaryFirst
