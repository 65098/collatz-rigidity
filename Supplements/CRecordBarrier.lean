import RecordBarrier
namespace RecordBarrier
open CrossScale Clock24 LandingLift CutCollision GateTest
theorem towersFull {x : Nat} (u : x%3≠0) (e : Unbounded x) (H : Nat) :
    ∃ a b, H<a ∧ a<b ∧ a%3≠0 ∧ b%3≠0 ∧
      ¬Drops a ∧ ¬Drops b ∧ (∃ i, run x i=a) ∧ (∃ j, run x j=b) ∧
      ∀ y z, Hits a y a → Hits b z b → Invisible y z := by
  obtain ⟨a,ha,ua,p,i,f⟩ := highRecord u e H
  obtain ⟨b,hb,ub,q,j,g⟩ := highRecord u e a
  refine ⟨a,b,ha,hb,ua,ub,p,q,⟨i,f⟩,⟨j,g⟩,barrier hb p q ?_⟩
  exact ⟨j,i,by rw [← f,← g,← shifted,← shifted,Nat.add_comm]⟩
#print axioms towersFull
end RecordBarrier
