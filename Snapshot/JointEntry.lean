import FirstClock
namespace JointEntry
open CrossScale Clock24 FirstClock ChargeLanding
def EndKey (x y d t : Nat) :=
  run y (d+t)=run x t ∧ odds y (d+t)=odds x t

theorem split (x y d t : Nat) :
    EndKey x y d t ↔ AtTime x (run y d) (odds y d) t := by
  unfold EndKey AtTime
  rw [shifted,splitOdds,Nat.add_comm (odds y d)]

theorem grow (x y d t : Nat) (p : EndKey x y d t) : EndKey x y d (t+1) := by
  unfold EndKey
  rw [← Nat.add_assoc,run,run,odds,odds,p.1,p.2]
  exact ⟨rfl,rfl⟩

theorem increment (x y d t : Nat) :
    (EndKey x y d (t+1) ∧ ¬EndKey x y d t) ↔
    Fresh x (run y d) (odds y d) (t+1) := by
  rw [split,split,lastTest]
  constructor
  · rintro ⟨p,h⟩
    refine ⟨p,fun e => h ⟨e,?_⟩⟩
    have q := p.2
    rw [odds,odds,e] at q
    omega
  · exact fun ⟨p,h⟩ => ⟨p,fun e => h e.1⟩

theorem base (x y d : Nat) (h : y%2=1) (p : 0<d) : ¬EndKey x y d 0 := by
  intro e
  have q := e.2
  rw [Nat.add_zero,odds] at q
  have L (i : Nat) : 0 < odds y (i+1) := by
    induction i with
    | zero => simp [odds,run,h]
    | succ i ih => rw [odds]; omega
  have := L (d-1)
  rw [Nat.sub_add_cancel p] at this
  omega

theorem oneFirst (x y d n : Nat) (o : y%2=1) (p : 0<d) :
    EndKey x y d n ↔ ∃ i, i<n ∧ Fresh x (run y d) (odds y d) (i+1) := by
  induction n with
  | zero => simp [base _ _ _ o p]
  | succ n ih =>
    constructor
    · intro e
      by_cases a : EndKey x y d n
      · obtain ⟨i,h,g⟩ := ih.mp a
        exact ⟨i,by omega,g⟩
      · exact ⟨n,by omega,(increment _ _ _ _).mp ⟨e,a⟩⟩
    · rintro ⟨i,h,g⟩
      by_cases a : i=n
      · subst i; exact ((increment _ _ _ _).mpr g).1
      · exact grow _ _ _ _ (ih.mpr ⟨i,by omega,g⟩)
#print axioms increment
#print axioms oneFirst
end JointEntry
