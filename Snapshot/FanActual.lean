-- Lean 4.19 / 4.30-rc2. No density inputs. All times and all root offsets.
import SpineFan
namespace FanActual
open SpineFan CrossScale Clock24 FloorRoot PrimitiveRoots OddCharge WordCover
open FloorUnion Classical FloorVisits MobileTail ExitDeadline

def cost (D k m T _B W l : Nat) :=
  m*budget (D+1) k T + 2*W*(T+1)*(l*(22*(19^k*2^l)+20^k*(9*k)))

theorem actual (a D k m T B W l : Nat) (pos : 0<a)
    (p : 2≤k) (dep : m*(k-1)+9*k≤D+1) (time : T=m*(9*k))
    (cap : 2*T<2^(D+1-m*(k-1))) (cut : 2^(D+1-m*(k-1))≤B+1)
    (size : T*(2*2^D)<B*W) (level : B<2^l) (h : 9*k≤l) :
    20^k*tally (fun i => High a B (2^D+i)) (2^D) ≤ cost D k m T B W l := by
  let N := 2^D
  let h0 := D+1-m*(k-1)
  let Q := fun i => ∃ z, Fan a z ∧ Arrive B T N z i
  have q : tally Q N ≤ 2*W*(T+1)*tally (Fan a) (2^l) := by
    apply sumCover _ _ (Arrive B T N)
    · rintro i _ ⟨z,u,t,b,e⟩
      exact ⟨z,Nat.lt_of_le_of_lt e.2.1 level,u,t,b,e⟩
    · exact fun _ _ _ => perTarget _ _ _ _ _ (by omega) size
  have b : tally (fun i => High a B (N+i)) N ≤ tally (Late N T h0) N+tally Q N := by
    unfold tally;rw [← TripleAverage.add]
    apply HubVariance.mono
    intro i _
    by_cases s : High a B (N+i)
    · rcases firstOrLate (n:=T) (i:=i) cut with ⟨z,t,g,y⟩|v
      · have u : Q i := ⟨z,project s y,t,g,y⟩
        simp [bit,s,u]
      · change Late N T h0 i at v
        simp [bit,s,v]
    · simp [bit,s]
  have w := schedule D k m T p dep cap (by omega)
  rw [← time] at w
  have v := Nat.mul_le_mul_left (20^k) q
  rw [Nat.mul_left_comm] at v
  apply Nat.le_trans (Nat.mul_le_mul_left _ b)
  rw [Nat.mul_add]
  exact Nat.add_le_add w (Nat.le_trans v (Nat.mul_le_mul_left _ (SpineFan.count a l k pos h)))

theorem minimum (a D k m T B W l : Nat) (pos : 0<a)
    (p : 2≤k) (dep : m*(k-1)+9*k≤D+1) (time : T=m*(9*k))
    (cap : 2*T<2^(D+1-m*(k-1))) (cut : 2^(D+1-m*(k-1))≤B+1)
    (size : T*(2*2^D)<B*W) (level : B<2^l) (h : 9*k≤l) :
    20^k*tally (fun i => HighMinimum a B (2^D+i)) (2^D) ≤ cost D k m T B W l := by
  apply Nat.le_trans _ (actual a D k m T B W l pos p dep time cap cut size level h)
  apply Nat.mul_le_mul_left
  unfold tally
  apply HubVariance.mono
  intro i _
  by_cases s : HighMinimum a B (2^D+i)
  · simp [bit,s,high s]
  · simp [bit,s]
#print axioms actual
#print axioms minimum
end FanActual
