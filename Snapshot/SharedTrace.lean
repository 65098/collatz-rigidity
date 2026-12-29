-- Lean 4.19.0. Only MobileTail (plus its transitive FloorVisits, PrimitiveRoots).
-- No unit, floor, first-hit or height requirement on the competing orbits.
import MobileTail
namespace SharedTrace
open CrossScale Clock24 FloorVisits PrimitiveRoots FloorUnion FloorBand
open OddCharge WordCover Classical MobileTail

def Trace (m : Nat) (U : Nat → Nat) (z : Nat) := ∃ a<m, ∃ t, run (U a) t=z

def Captured (B n N m : Nat) (U : Nat → Nat) (i : Nat) :=
  ∃ z t, t≤n ∧ Landing B (N+i) z t ∧ ∃ s≤t, Trace m U (run (N+i) s)

theorem projection (B n N m : Nat) (U : Nat → Nat) (i : Nat) :
    Captured B n N m U i ↔ ∃ z, Arrive B n N z i ∧ Trace m U z := by
  constructor
  · rintro ⟨z,t,h,p,s,b,a,l,j,e⟩
    exact ⟨z,⟨t,h,p⟩,a,l,j+(t-s),by rw [shifted,e,← shifted,Nat.add_sub_of_le b,p.1]⟩
  · rintro ⟨z,⟨t,h,p⟩,g⟩
    exact ⟨z,t,h,p,t,Nat.le_refl _,by rwa [p.1]⟩

theorem traceCore (l k m : Nat) (U : Nat → Nat) :
    tally (fun z => Core (radius l k) (9*k) z ∧ Trace m U z) (2^l) ≤ 9*k*m := by
  let Y := radius l k
  have a : tally (fun z => Core Y (9*k) z ∧ Trace m U z) (2^l) ≤
      (9*k)*tally (fun _ => True) m := by
    apply sumCover _ _ (fun a z => Hit Y (9*k) (U a) z)
    · rintro i _ ⟨c,a,r,t,g⟩
      exact ⟨a,r,trivial,c,t,g⟩
    · intro a _ _
      simpa only [tally,Nat.zero_add] using visits Y (9*k) (U a) 0 (2^l)
  have h (r : Nat) : tally (fun _ => True) r=r := by
    unfold tally
    induction r with
    | zero => rfl
    | succ j ih => rw [bill,ih];simp [bit]
  rwa [h] at a

theorem traceBudget (l k m : Nat) (U : Nat → Nat) (h : 9*k≤l) :
    20^k*tally (Trace m U) (2^l) ≤ 22*(19^k*2^l)+20^k*(9*k*m) := by
  let C := Core (radius l k) (9*k)
  have g : tally (Trace m U) (2^l) ≤
      tally (fun z => ¬ C z) (2^l)+tally (fun z => C z ∧ Trace m U z) (2^l) := by
    unfold tally
    rw [← TripleAverage.add]
    apply HubVariance.mono
    intro i _
    by_cases e : C i
    · simp [bit,e]
    · simp [bit,e];split <;> omega
  have w := Nat.mul_le_mul_left (20^k) g
  rw [Nat.mul_add] at w
  exact Nat.le_trans w (Nat.add_le_add (prefLoss k l h) (Nat.mul_le_mul_left _ (traceCore l k m U)))

theorem total (B n N W l k m : Nat) (U : Nat → Nat)
    (cap : 2*n≤B) (size : n*(2*N)<B*W) (level : B<2^l) (h : 9*k≤l) :
    20^k*tally (Captured B n N m U) N ≤
    2*W*(n+1)*(22*(19^k*2^l)+20^k*(9*k*m)) := by
  have q : tally (Captured B n N m U) N ≤ 2*W*(n+1)*tally (Trace m U) (2^l) := by
    apply sumCover _ _ (Arrive B n N)
    · intro i _ p
      obtain ⟨z,g,f⟩ := (projection _ _ _ _ _ _).mp p
      obtain ⟨t,u,v⟩ := g
      exact ⟨z,Nat.lt_of_le_of_lt v.2.1 level,f,t,u,v⟩
    · intro z _ _
      exact perTarget _ _ _ _ _ cap size
  have s := Nat.mul_le_mul_left (20^k) q
  rw [Nat.mul_left_comm (20^k) (2*W*(n+1))] at s
  exact Nat.le_trans s (Nat.mul_le_mul_left _ (traceBudget l k m U h))
#print axioms projection
#print axioms traceCore
#print axioms total
end SharedTrace
