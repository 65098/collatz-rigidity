-- Lean 4.19.0. SharedFloors.joint (MobileTail, ForwardFloors) and SharedGate.batch.
import SharedFloors
import SharedGate
namespace AfterGate
open SharedFloors SharedGate PrimitiveRoots PrimitiveTail ForwardFloors MobileTail
open FloorUnion FloorVisits CrossScale Clock24 OddCharge WordCover Classical

theorem retreat {x t B : Nat} (p : HighFloor B (run x t)) (s : Nat) (h : s≤t) :
    HighFloor B (run x s) := by
  intro y j a e
  apply p y (j+(t-s)) a
  rw [shifted,e,← shifted,Nat.add_sub_of_le h]

-- A delayed high floor gives a whole prefix. A subsequent drop gives the deadline.
theorem restart {B n N l k D m i z r t Q : Nat}
    (level : B<2^l) (f : ¬Fault B n N l k D m i) (p : Landing B (N+i) z r)
    (s : r≤n) (t0 : t<m) (eq : Q+1=radius (l+t) (depth D t)) :
    HighFloor Q (run (N+i) (r+t)) ∧ run (N+i) (r+t+9*depth D t)≤Q := by
  have h : Good D l t z := by
    apply Classical.byContradiction
    intro w
    by_cases b : 0<9*k
    · exact f ⟨z,⟨r,s,p⟩,.inr ⟨z,Nat.lt_of_le_of_lt p.2.1 level,⟨t,by omega,by omega,w⟩,
        0,b,rfl⟩⟩
    · exact f ⟨z,⟨r,s,p⟩,.inl ⟨z,Nat.lt_of_le_of_lt p.2.1 level,0,by omega,rfl⟩⟩
  rw [shifted (N+i) (r+t),shifted (N+i) r,p.1]
  constructor
  · intro y j _ e
    exact Nat.lt_of_not_ge fun a => h.1 ⟨y,by omega,j,e⟩
  · have := h.2
    omega

def Delayed (B n N t u i : Nat) :=
  (N+i)%3≠0 ∧ u%3≠0 ∧ ∃ z r, r≤n ∧ Landing B (N+i) z r ∧
    ∃ a b, a≤r+t ∧ run (N+i) a=run u b

theorem pay {B n N l k D m i t Q u : Nat}
    (level : B<2^l) (f : ¬Fault B n N l k D m i) (e : Delayed B n N t u i)
    (t0 : t<m) (eq : Q+1=radius (l+t) (depth D t)) :
    Paid Q (n+t+9*depth D t) N u i := by
  obtain ⟨v,w,z,r,s,p,a,b,h,c⟩ := e
  obtain ⟨high,low⟩ := restart level f p s t0 eq
  obtain ⟨j,g,o⟩ := least (P:=fun j => run (N+i) j≤Q) ⟨_,low⟩
  have y := o _ low
  exact ⟨⟨v,w,a,b,c,retreat high _ h⟩,_,j,by omega,rfl,g,fun q h =>
    Nat.lt_of_not_ge fun d => Nat.not_le_of_gt h (o q d)⟩

theorem batch (B n N W l k D m t Q V M : Nat) (U : Nat → Nat)
    (cap : 2*n≤B) (size : n*(2*N)<B*W)
    (level : B<2^l) (h : 9*k≤l) (g : 378*(D+m)≤l)
    (t0 : t<m) (eq : Q+1=radius (l+t) (depth D t))
    (cap2 : 2*(n+t+9*depth D t)≤Q) (size2 : (n+t+9*depth D t)*(2*N)<Q*V) :
    (20^k*2^D)*tally (fun i => ∃ j<M, Delayed B n N t (U j) i) N ≤
    (2*W*(n+1))*(2^D*(22*(9*k+1)*(19^k*2^l))+20^k*((9*k)*(44*2^l))) +
    (20^k*2^D)*(2*V*(n+t+9*depth D t+1)*M) := by
  let P := fun i => ∃ j<M, Delayed B n N t (U j) i
  let F := Fault B n N l k D m
  let R := fun i => ∃ j<M, Paid Q (n+t+9*depth D t) N (U j) i
  have a : tally P N ≤ tally F N+tally R N := by
    unfold tally
    rw [← TripleAverage.add]
    apply HubVariance.mono
    intro i _
    by_cases f : F i
    · unfold bit; rw [if_pos f];split <;> omega
    by_cases b : P i
    · obtain ⟨j,p,q⟩ := b
      have r : R i := ⟨j,p,pay level f q t0 eq⟩
      unfold bit;rw [if_pos r];split <;> omega
    · simp [bit,b]
  apply Nat.le_trans (Nat.mul_le_mul_left _ a)
  rw [Nat.mul_add]
  exact Nat.add_le_add (joint _ _ _ _ _ _ _ _ cap size level h g)
    (Nat.mul_le_mul_left _ (SharedGate.batch _ _ _ _ _ U cap2 size2))
#print axioms restart
#print axioms batch
end AfterGate
