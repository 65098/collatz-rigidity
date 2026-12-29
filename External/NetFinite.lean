import NetBad
namespace NetFinite
open Finset Classical CrossScale NetCharge NetSum NetBad GateTest Filter Topology
noncomputable section

def fails (J x : ℕ) := 0<x ∧ ∀ i ≤ J, run x i ≠ 1
def signed (N : ℕ) := ∑ x ∈ range N, part (fails N) x
def threshold (k : ℕ) := 2*2^(4*k)

theorem contains {x : ℕ} (h : E x) (J : ℕ) : fails J x :=
  ⟨h.1,fun i _ e => h.2 ⟨i,e⟩⟩

theorem tested (x : ℕ) : ∀ᶠ N : ℕ in atTop, (x<N ∧ fails N x) ↔ E x := by
  by_cases a : E x
  · filter_upwards [eventually_gt_atTop x] with N g
    exact iff_of_true ⟨g,contains a N⟩ a
  by_cases p : 0<x
  · obtain ⟨i,g⟩ := show Converges x from by_contra fun y => a ⟨p,y⟩
    filter_upwards [eventually_ge_atTop i] with N u
    exact iff_of_false (fun v => v.2.2 i u g) a
  filter_upwards with N
  exact iff_of_false (fun v => p v.2.1) a

theorem limit : Tendsto signed atTop (𝓝 F) := by
  let f := fun N : ℕ => part (fun x => x<N ∧ fails N x)
  have u (x) : Tendsto (fun N => f N x) atTop (𝓝 (part E x)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [tested x] with N h
    simp only [f,part,h]
  have g : ∀ᶠ N in atTop, ∀ x, ‖f N x‖ ≤ |charge x| := by
    filter_upwards with N x
    unfold f part
    split <;> simp
  apply (tendsto_tsum_of_dominated_convergence absolute u g).congr'
  filter_upwards with N
  rw [tsum_eq_sum (s:=range N) (fun x a => by simp [f,part,mem_range.mpr.mt a])]
  exact sum_congr rfl (fun x a => by simp only [f,part,mem_range.mp a,true_and])

theorem remainder {k : ℕ} (p : 1 ≤ k) :
    F ≤ (∑ x ∈ range (threshold k), part E x) + StreamCost.tail k := by
  apply le_of_tendsto (paid E).hasSum.tendsto_sum_nat
  filter_upwards [eventually_ge_atTop (threshold k)] with N h
  rw [←sum_range_add_sum_Ico _ h]
  apply add_le_add le_rfl
  unfold part
  rw [←sum_filter]
  exact upper p fun x a => (mem_Ico.mp (mem_filter.mp a).1).1

theorem criterion : (∀ ε : ℝ, 0<ε → ∀ L : ℕ, ∃ N ≥ L, signed N < ε) ↔
    ∀ x, 0<x → Converges x := by
  rw [←NetBad.equivalent]
  constructor
  · intro h
    by_contra! u
    obtain ⟨L,g⟩ := eventually_atTop.1 (limit.eventually (lt_mem_nhds (half_lt_self u)))
    obtain ⟨N,a,b⟩ := h _ (half_pos u) L
    exact b.not_ge (g N a).le
  intro h ε p L
  exact ((eventually_ge_atTop L).and (limit.eventually_lt_const (h.trans_lt p))).exists
#print axioms criterion
end
end NetFinite
