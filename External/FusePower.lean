import FuseCover
namespace FusePower
open Finset Classical FuseFamily FuseShift FuseBlocks FuseTime GateTest
open FuseSieve ResidueBudget FuseCover FuseGoal Filter
noncomputable section

def large (C m M q B : ℕ) :=
  0 < B ∧ 4112*factor C m*q*(2*M+2) ≤ (B:ℝ)

theorem available (C m M q : ℕ) : ∃ B, large C m M q B := by
  obtain ⟨B,b⟩ := exists_nat_gt (4112*factor C m*q*(2*M+2))
  have a : 0 < (B:ℝ) := lt_of_le_of_lt (by unfold factor;positivity) b
  exact ⟨B,by exact_mod_cast a,b.le⟩

/-- The parameters q,B are fixed before sending the width R to infinity. -/
def Bound := ∀ D C : ℕ, ∃ M Q m q B : ℕ, Good (16*C+1) M Q m ∧ 0 < q ∧ large C m M q B ∧
  ∀ L : ℕ, ∃ n k R : ℕ, L < k ∧ L ≤ R ∧ k*k+k ≤ n ∧ n ≤ 2*(k*k) ∧
    (B*B+50)*(R*R) ≤ 49*n ∧ ∃ F, admissible n k M R F ∧
      ∃ I J : Budget, 4*factor C m*screened n k D C M Q m I F q J < (k:ℝ)+1

theorem sufficient (h : Bound) : FuseGoal.Bound := by
  intro D C
  obtain ⟨M,Q,m,q,B,g,_,⟨p,l⟩,f⟩ := h D C
  obtain ⟨T,u⟩ := ready
  obtain ⟨b,w⟩ := exists_nat_gt (FuseWarm.K T+51)
  obtain ⟨N,t⟩ := eventually_atTop.1 (FuseSchedule.covers 0 0)
  refine ⟨M,Q,m,g,?_⟩
  intro L
  obtain ⟨n,k,R,a,r,d,v,y,F,j,I,J,e⟩ := f (L+M+b+N)
  obtain ⟨H,_,z⟩ := FuseCover.upper u p (w.le.trans (by exact_mod_cast (show b ≤ R by omega)))
    d (by omega : M ≤ k) y (t k (by omega)) j I J D C Q m q
  refine ⟨n,k,by omega,d,v,fun _ _ => H,?_⟩
  have o : 0 < (B:ℝ) := by exact_mod_cast p
  apply lt_of_mul_lt_mul_left _ o.le
  have s : 0 ≤ factor C m := by unfold factor;positivity
  linarith only [mul_le_mul_of_nonneg_left z s,mul_lt_mul_of_pos_left e o,
    mul_le_mul_of_nonneg_right l (show 0 ≤ (k:ℝ)+1 by positivity)]

theorem necessity (bad : ∃ x, 0 < x ∧ ¬Converges x) :
    ∃ D C : ℕ, ∀ M Q m q B : ℕ, Good (16*C+1) M Q m → 0 < q → large C m M q B →
    ∃ L : ℕ, ∀ n k R : ℕ, L < k → L ≤ R → k*k+k ≤ n → n ≤ 2*(k*k) →
      (B*B+50)*(R*R) ≤ 49*n → ∀ F, admissible n k M R F →
      ∀ I J : Budget, (k:ℝ)+1 ≤ 4*factor C m*screened n k D C M Q m I F q J := by
  obtain ⟨x,p,v⟩ := bad
  have e : ¬Bound := fun h => v (FuseGoal.criterion.mp (sufficient h) x p)
  unfold Bound at e
  push Not at e
  exact e
#print axioms necessity
end
end FusePower
