import TimedExact
namespace TimedReverse
open Classical GateTest Filter Topology GridAverage TimedClock TimedCriterion
noncomputable section

theorem reverse (a : ∀ x, 0<x → Converges x) : tight := by
  intro A L _
  obtain ⟨K,g⟩ := eventually_atTop.1 (TimedExact.ifAll a A)
  let N := K+L+GridColumn.size (A*L)
  have r : K ≤ N*W L :=
    (show K ≤ N by unfold N;omega).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  exact ⟨A,L,N,le_rfl,le_rfl,by unfold N;omega,by unfold N;omega,g _ r⟩

theorem proportion : tight ↔ ∀ x, 0<x → Converges x := ⟨sufficient,reverse⟩

theorem variance : rare fluct ↔ ∀ x, 0<x → Converges x := equivalence.trans proportion

theorem criterion : Tendsto (fun M => ((M-TimedMean.mass (limit M) M:ℕ):ℝ)/M) atTop (𝓝 0)
    ↔ ∀ x, 0<x → Converges x := by
  refine ⟨?_,fun a => TimedMinimum.decay (F:=fun M => M-TimedMean.mass (limit M) M)
    (TimedExact.ifAll a)⟩
  intro g
  apply sufficient
  intro A L _
  have h := g.const_mul (A:ℝ)
  rw [mul_zero] at h
  obtain ⟨K,e⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)))
  let N := K+L+GridColumn.size (A*L)+1
  let M := N*W L
  have p : K+1 ≤ M := (show K+1 ≤ N by unfold N;omega).trans
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have b := e M (by omega)
  change (A:ℝ)*(((M-TimedMean.mass (limit M) M:ℕ):ℝ)/M) < 1 at b
  rw [←mul_div_assoc,div_lt_one (Nat.cast_pos.mpr (by omega : 0<M))] at b
  refine ⟨A,L,N,le_rfl,le_rfl,by unfold N;omega,by unfold N;omega,?_⟩
  change A*(M-TimedMean.mass (limit M) M) < M
  exact_mod_cast b
#print axioms variance
#print axioms criterion
end
end TimedReverse
