import SharedTrace
import ForwardFloors

namespace PostLandingTrace
open CrossScale Clock24 FloorVisits PrimitiveRoots FloorUnion MobileTail SharedTrace

/-- The encounter can occur any time up to and including H steps after
the first landing. Time on the other orbit is unrestricted. -/
def Delayed (B n N m H : Nat) (U : Nat → Nat) (i : Nat) :=
  ∃ z t, t≤n ∧ Landing B (N+i) z t ∧ ∃ s≤t+H, Trace m U (run (N+i) s)

theorem projection (B n N m H : Nat) (U : Nat → Nat) (i : Nat) :
    Delayed B n N m H U i ↔ ∃ z, Arrive B n N z i ∧ Trace m U (run z H) := by
  constructor
  · rintro ⟨z,t,h,p,s,b,a,l,j,e⟩
    refine ⟨z,⟨t,h,p⟩,a,l,j+(t+H-s),?_⟩
    rw [shifted,e,← shifted,Nat.add_sub_of_le b,shifted,p.1]
  · rintro ⟨z,⟨t,h,p⟩,g⟩
    exact ⟨z,t,h,p,t+H,Nat.le_refl _,by rwa [shifted,p.1]⟩

theorem zeroDelay (B n N m : Nat) (U : Nat → Nat) (i : Nat) :
    Delayed B n N m 0 U i ↔ Captured B n N m U i := Iff.rfl

theorem total (B n N W l k m H : Nat) (U : Nat → Nat)
    (cap : 2*n≤B) (size : n*(2*N)<B*W) (level : B<2^l) (depth : 9*k≤l+H) :
    20^k*tally (Delayed B n N m H U) N ≤
      2*W*(n+1)*(2^H*(22*(19^k*2^(l+H))+20^k*(9*k*m))) := by
  have q : tally (Delayed B n N m H U) N ≤
      2*W*(n+1)*tally (fun z => Trace m U (run z H)) (2^l) := by
    apply sumCover _ _ (Arrive B n N)
    · intro i _ p
      obtain ⟨z,⟨t,u,v⟩,f⟩ := (projection _ _ _ _ _ _ _).mp p
      exact ⟨z,Nat.lt_of_le_of_lt v.2.1 level,f,t,u,v⟩
    · exact fun _ _ _ => perTarget _ _ _ _ _ cap size
  have r := Nat.mul_le_mul_left (20^k) (ForwardFloors.pull (Trace m U) l H)
  rw [Nat.mul_left_comm (20^k) (2^H)] at r
  have s := Nat.mul_le_mul_left (20^k) q
  rw [Nat.mul_left_comm (20^k) (2*W*(n+1))] at s
  exact Nat.le_trans s (Nat.mul_le_mul_left _ (Nat.le_trans r
    (Nat.mul_le_mul_left _ (SharedTrace.traceBudget (l+H) k m U depth))))

end PostLandingTrace
