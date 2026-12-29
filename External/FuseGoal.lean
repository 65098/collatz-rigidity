import FuseSieve
namespace FuseGoal
open Finset Classical GateTest FuseSieve ResidueBudget ResidueHarmonic Filter Topology
noncomputable section

def factor (C m : ℕ) := 4*((16*C+1:ℕ):ℝ)*3^m

theorem small (M C m : ℕ) : ∃ N : ℕ, ∀ k ≥ N, 2*factor C m*err M k < 1 := by
  have e : Tendsto (fun k => 2*factor C m*err M k) atTop (𝓝 0) := by
    simpa using (decay M).const_mul (2*factor C m)
  exact eventually_atTop.1 (e.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))

/-- Use one fixed choice of sieve constants for arbitrarily large widths. -/
def Bound := ∀ D C : ℕ, ∃ M Q m : ℕ, Good (16*C+1) M Q m ∧
  ∀ L : ℕ, ∃ n k : ℕ, L < k ∧ k*k+k ≤ n ∧ n ≤ 2*(k*k) ∧
    ∃ J : Budget, 2*factor C m*cost n k D C M Q m J < (k:ℝ)+1

theorem sufficient (h : Bound) : ResidueHarmonic.Bound := by
  intro D C L
  obtain ⟨M,Q,m,g,w⟩ := h D C
  obtain ⟨N,t⟩ := small M C m
  obtain ⟨n,k,l,d,v,J,p⟩ := w (L+M+N+225*(16*C+1))
  obtain ⟨H,_,a⟩ := bound d (by omega : M ≤ k) D C Q m
  refine ⟨M,Q,m,n,k,g,by omega,by omega,by omega,d,v,fun _ => H,?_⟩
  change factor C m*mass n k D C (fun _ => H) M Q m < (k:ℝ)+1
  have f : 0 ≤ factor C m := by unfold factor;positivity
  linarith only [p,mul_le_mul_of_nonneg_left (a H le_rfl J) f,
    mul_lt_mul_of_pos_right (t k (by omega)) (show 0 < (k:ℝ)+1 by positivity)]

theorem empty (h : ∀ x, 0 < x → Converges x) (n k D C M Q m : ℕ)
    (d : k*k+k ≤ n) (u : M ≤ k) (t : (0,0) ∈ FuseSchedule.tags k) :
    genuine n k D C M Q m = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y Y
    obtain ⟨Z,_,p⟩ := mem_filter.mp Y
    obtain ⟨s,S,a⟩ := mem_biUnion.mp Z
    obtain ⟨f,_,_⟩ := ResidueImage.interval d u S a
    have b : 0 < 3^s := by positivity
    exact p (0,0) t (h _ (by simp [FuseFamily.map];omega))

theorem criterion : Bound ↔ ∀ x, 0 < x → Converges x := by
  refine ⟨fun h => ResidueHarmonic.criterion.mp (sufficient h),?_⟩
  intro h D C
  obtain ⟨m,g⟩ := ResidueBudget.choose (16*C+1) (by omega)
  let M := 800*(16*C+1)
  let Q := 8*(16*C+1)*(2*M+2)
  refine ⟨M,Q,m,g,?_⟩
  intro L
  obtain ⟨N,t⟩ := eventually_atTop.1 (FuseSchedule.covers 0 0)
  let k := L+M+N+1
  let n := k*k+k
  have u : M ≤ k := by unfold k;omega
  have j : 0 < k := by unfold k;omega
  have v := Nat.le_mul_of_pos_right k j
  obtain ⟨H,_,w⟩ := stabilize n k D C M Q m
  refine ⟨n,k,by unfold k;omega,le_rfl,by rw [two_mul];exact Nat.add_le_add_left v _,
    fun _ _ => H,?_⟩
  have e := empty h n k D C M Q m le_rfl u (t k (by unfold k;omega))
  unfold cost
  rw [w H le_rfl,e,sum_empty,mul_zero]
  positivity

theorem necessary (bad : ∃ x, 0 < x ∧ ¬Converges x) :
    ∃ D C : ℕ, ∀ M Q m : ℕ, Good (16*C+1) M Q m →
      ∃ L : ℕ, ∀ n k : ℕ, L < k → k*k+k ≤ n → n ≤ 2*(k*k) →
        ∀ J : Budget, (k:ℝ)+1 ≤ 2*factor C m*cost n k D C M Q m J := by
  have f : ¬Bound := by
    obtain ⟨x,p,q⟩ := bad
    exact fun h => q (criterion.mp h x p)
  unfold Bound at f
  push Not at f
  exact f
#print axioms necessary
end
end FuseGoal
