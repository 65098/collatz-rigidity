import ActiveAfter
namespace AuditClock
open ActiveClock CrossScale Clock24 AdjacentSmall SummitResidue GateTest
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

theorem values :
    run 31 14 = 350 ∧ run 32 14 = 2 ∧ odds 31 14 = 11 ∧ odds 32 14 = 5 ∧
    run 350 52 = 2 ∧ odds 350 52 = 28 ∧ 2^52 < (3:ℕ)^33 := by decide +kernel

theorem separation :
    31 < (2:ℕ)^14 ∧ Bad 14 31 ∧ gap 31 14 = 6 ∧
    run 31 14 < 3^5 * run 32 14 ∧ caught 5 14 31 := by
  obtain ⟨a,b,c,d,e,f,_⟩ := values
  have active : Bad 14 31 := by
    intro q
    have g := q.1
    change run 31 14 = run 32 14 at g
    omega
  refine ⟨by decide,active,by decide +kernel,by decide +kernel,active,52,0,?_,?_,?_⟩
  · change run 31 (14+52) = run 32 (14+0)
    decide +kernel
  · intro q
    change odds 31 14 ≤ odds 32 14 at q
    omega
  · intro _
    change light 5 (run 32 14) (run 31 14) 0 52
    rw [a,b]
    exact ⟨0,by decide +kernel,by decide +kernel⟩

theorem repaired {x t K : ℕ} (p : 2^t ≤ x) (w : caught K t x) : gap x t ≤ K := by
  rw [ActiveExit.periodic]
  exact (bound p w).2

theorem shell {u m : ℕ} (p : 2^m ≤ u) : 2^(m+1) ≤ 2*u ∧ 2^(m+1) ≤ 2*u+1 := by
  rw [pow_succ']
  omega
#print axioms values
#print axioms separation
#print axioms repaired
#print axioms shell
end AuditClock
