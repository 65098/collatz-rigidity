-- Lean 4.19.0. Requires ForwardFloors and SharedGate.
import ForwardFloors
import SharedGate
namespace FloorLadder
open CrossScale Clock24 ForwardFloors SharedGate
-- No requirement that y be a unit.
theorem gain {x B m i j L : Nat} (f : Falling B m x) (early : i<m)
    (gap : i+9*depth B i≤j) (p : HighFloor L (run x j)) :
    ∀ y r, run y r=run x i → L+1<y := by
  intro y r e
  obtain ⟨z,u,l,t,w⟩ := f i early y r e j gap
  have := p z t u w
  omega

-- If two sources have the same high tail, both inherit a strict height margin.
theorem ladder {x B m L : Nat} (f : Falling B m x) (times : Nat → Nat)
    (q : Nat) (ok : ∀ i<q, times i<m ∧ times i+9*depth B (times i)≤times (i+1))
    (p : HighFloor L (run x (times q))) :
    HighFloor (L+q) (run x (times 0)) := by
  induction q generalizing L with
  | zero => exact p
  | succ q ih =>
    obtain ⟨a,b⟩ := ok q (by omega)
    have u : HighFloor (L+1) (run x (times q)) :=
      fun y r _ e => gain f a b p y r e
    rw [show L+q.succ=L+1+q by omega]
    exact ih (fun i h => ok i (by omega)) u

-- The converse fails: for m=1 the sole condition forces a drop by 378*B,
-- yet the floor can already equal 1 after two steps.
theorem immediate (B : Nat) (b : 0<B) : Falling B 1 4 ∧ ¬HighFloor 1 (run 4 2) := by
  have a : run 4 2=1 := by decide
  constructor
  · intro t l y i e j h
    have t0 : t=0 := by omega
    subst t
    have g : 2≤j := by unfold depth at h;omega
    have s : 1<y := by
      have ends (i : Nat) : run 1 i=1 ∨ run 1 i=2 := by
        induction i with
        | zero => exact Or.inl rfl
        | succ i ih =>
          rw [run]
          rcases ih with h|h <;> rw [h] <;> decide
      have zero (i : Nat) : run 0 i=0 := by
        induction i with
        | zero => rfl
        | succ i ih => rw [run,ih];rfl
      change run y i=4 at e
      by_cases z : y=0
      · subst y;rw [zero] at e;omega
      by_cases z1 : y=1
      · subst y;have := ends i;omega
      omega
    exact ⟨1,by decide,s,j-2,by rw [← a,← shifted,Nat.add_sub_of_le g]⟩
  · intro p
    have := p 1 0 (by decide) (by rw [a];rfl)
    omega
#print axioms ladder
#print axioms immediate
end FloorLadder
