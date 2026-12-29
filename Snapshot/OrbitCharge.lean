-- Lean 4.19.0. Uses LateTrace, SharedTrace, ExitDeadline.
import LateTrace
import ExitDeadline
namespace OrbitCharge
open CrossScale Clock24 OddCharge PrimitiveRoots FloorVisits MobileTail
open SharedTrace WordCover Classical

def Ever (B m : Nat) (U : Nat → Nat) (x : Nat) :=
  ∃ z t, Landing B x z t ∧ Trace m U z

-- All landing times are included. The competing orbits have no deadline.
theorem uniform (D j k s m W : Nat) (U : Nat → Nat)
    (p : 2≤k) (d : 9*k≤j) (e : D+1=j+s*(k-1))
    (cap : 2*(s*(9*k))<2^j)
    (size : s*(9*k)*(2*2^D)<2^j*W) :
    20^k*tally (fun i => Ever (2^j) m U (2^D+i)) (2^D) ≤
    2*W*(s*(9*k)+1)*(22*(19^k*2^(j+1))+20^k*(9*k*m)) +
    s*ExitDeadline.budget (D+1) k (s*(9*k)) := by
  let n := s*(9*k)
  have u : tally (fun i => Ever (2^j) m U (2^D+i)) (2^D) ≤
      tally (Captured (2^j) n (2^D) m U) (2^D) +
      tally (ExitDeadline.Late (2^D) n j) (2^D) := by
    unfold tally
    rw [← TripleAverage.add]
    apply HubVariance.mono
    intro i _
    by_cases h : Ever (2^j) m U (2^D+i)
    · rw [bit,if_pos h]
      obtain ⟨z,t,b,g⟩ := h
      by_cases a : t≤n
      · have f := (projection _ n (2^D) _ _ i).mpr ⟨z,⟨t,a,b⟩,g⟩
        simp [bit,f]
      · have r : ExitDeadline.Late (2^D) n j i :=
          fun v o => Nat.le_of_lt (b.2.2 v (by omega))
        simp [bit,r]
    · simp [bit,h]
  have l : D+1-s*(k-1)=j := by omega
  have t := ExitDeadline.schedule D k s n p (by omega) (by rw [l];exact cap) (Nat.le_refl _)
  rw [l] at t
  have v := Nat.mul_le_mul_left (20^k) u
  rw [Nat.mul_add] at v
  have high : 2^j<2^(j+1) := by
    have := Nat.pow_pos (by decide : 0<2) (n:=j)
    rw [Nat.pow_succ];omega
  exact Nat.le_trans v (Nat.add_le_add
    (SharedTrace.total _ n _ _ _ _ _ _ (Nat.le_of_lt cap) size high (by omega)) t)

theorem arbitraryLate (a D j k s m W : Nat) (U : Nat → Nat)
    (lo : a≤2^j) (p : 2≤k) (d : 9*k≤j) (e : D+1=j+s*(k-1))
    (cap : 2*(s*(9*k))<2^j)
    (size : s*(9*k)*(2*2^D)<2^j*W) :
    ∃ H, ∀ R≥H, 20^k*tally (fun i => LateTrace.Late a R m U (2^D+i)) (2^D) ≤
    2*W*(s*(9*k)+1)*(22*(19^k*2^(j+1))+20^k*(9*k*m)) +
    s*ExitDeadline.budget (D+1) k (s*(9*k)) := by
  obtain ⟨r,h⟩ := LateTrace.finite a (2^j)
  refine ⟨2^r*2^j,?_⟩
  intro R w
  apply Nat.le_trans _ (uniform D j k s m W U p d e cap size)
  apply Nat.mul_le_mul_left
  unfold tally
  apply HubVariance.mono
  intro i _
  by_cases z : LateTrace.Late a R m U (2^D+i)
  · have t : Ever (2^j) m U (2^D+i) := LateTrace.shadows lo h w z
    simp [bit,z,t]
  · simp [bit,z]
#print axioms uniform
#print axioms arbitraryLate
end OrbitCharge
