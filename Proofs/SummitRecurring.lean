import SummitBudget
import SummitMargin
import Proofs.SummitFrequency

namespace SummitRecurring
open SummitBudget GuardSummit SummitTripleFailure

/-- Every interval of this length contains a synchronized group with
a failed root whose summit exceeds its binary logarithm by more than K. -/
theorem recurring (K L : Nat) :
    ∃ k≥L, k<L+3^(depth K 3) ∧ ∃ r<3, ∃ a n,
      n=1885+16384*k+2*r ∧ Family a n ∧ Fails a n ∧ a.log2+K<n := by
  obtain ⟨s,b,q⟩ := SummitBudget.batch K 3 (fun i => 1885+16384*L+2*i)
    (by intro i;dsimp;omega)
  obtain ⟨r,l,a,ha,y,f⟩ := SummitFrequency.group (L+s)
  refine ⟨L+s,Nat.le_add_right _ _,Nat.add_lt_add_left b L,r,l,a,_,rfl,y,f,?_⟩
  have paid := q r l
  rw [show 1885+16384*L+2*r+16384*s=1885+16384*(L+s)+2*r by omega] at paid
  obtain ⟨j,_,g⟩ := paid
  have z := SummitMargin.small (K:=K) (j:=j) y g
  apply SummitGap.exp (by decide : 0<2)
  rw [Nat.pow_add,Nat.mul_comm]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
    (Nat.lt_succ_of_le (Nat.log2_self_le (Nat.ne_of_gt ha))) (Nat.two_pow_pos K)) z

end SummitRecurring
