import EventualLateLimit
import FloorRayExit
import FloorRayBudget

/-! On a fixed coalescence class the high-set net vanishes eventually
for a repeated orbit. An injective orbit forces a scaled net lower bound. -/
namespace FloorRayTest
open Filter CrossScale FloorCanonical EventualFloorFlow UnitUniform NetSum
noncomputable section
variable {x N y : ℕ}

def scaled (x N : ℕ) : ℝ :=
  N * net (fun y => least y = least x ∧ high N y)

theorem late (l : 0<N) (s : least y = least x) (h : high N y) :
    EventualLate.late N x := by
  have p : 0<y := l.trans_le (le_trans h (FloorAtomTail.min_le y 0))
  have q : 0<x := by
    by_contra! u
    have e := (spec p).1
    rw [s,Nat.eq_zero_of_le_zero u] at e
    simp [least] at e
  obtain ⟨i,j,r⟩ := (eq_iff q p).mp s.symm
  exact ⟨i,by rw [r]; exact le_trans h (EventualLate.tail y j)⟩

theorem zero (a : ¬ Function.Injective (run x)) :
    ∀ᶠ N in atTop, scaled x N = 0 := by
  filter_upwards [EventualLateLimit.trapped a,eventually_gt_atTop 0] with N h p
  have u (y : ℕ) : ¬ (least y = least x ∧ high N y) :=
    fun w => h (late p w.1 w.2)
  simp [scaled,net,part,u]

theorem lower (a : Function.Injective (run x)) (l : 2*x+1<N) :
    eta ≤ scaled x N := by
  obtain ⟨b,e,u,g⟩ := FloorRayExit.witness a l
  exact FloorRayBudget.single (G:=fun y => least y = least x)
    (by intro y; dsimp; rw [FloorLaw.stable]) g e u

theorem criterion (x : ℕ) :
    ¬Function.Injective (run x) ↔
      ∃ N > 2*x+1, (N:ℝ) * net (fun y => least y = least x ∧ high N y) < eta := by
  constructor
  · intro a
    obtain ⟨N,l,t⟩ := ((eventually_gt_atTop (2*x+1)).and (zero a)).exists
    exact ⟨N,l,t.trans_lt eta_pos⟩
  rintro ⟨N,l,h⟩ a
  exact h.not_ge (lower a l)

theorem limit (x : ℕ) :
    Tendsto (scaled x) atTop (nhds 0) ↔ ¬Function.Injective (run x) := by
  constructor
  · intro t
    exact (criterion x).mpr (((eventually_gt_atTop (2*x+1)).and
      (t.eventually (gt_mem_nhds eta_pos))).exists)
  exact fun h => tendsto_const_nhds.congr' ((zero h).mono (fun _ t => t.symm))

#print axioms zero
#print axioms lower
#print axioms criterion
#print axioms limit
end
end FloorRayTest
