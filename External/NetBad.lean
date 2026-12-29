import NetBounds
namespace NetBad
open Finset Classical CrossScale NetCount NetSum GateTest CollatzResearch Filter Topology
noncomputable section

def E (x : ℕ) := 0<x ∧ ¬Converges x
def F := net E

theorem stable (x : ℕ) : E (T x) ↔ E x := by
  have p : 0<T x ↔ 0<x := by unfold T;split <;> omega
  have e : Converges x ↔ Converges (T x) := WordCover.reach x 1
  rw [E,E,p,←e]

theorem count (N : ℕ) : num E N = badPrefix N := by
  rw [←CollatzDensity.countPrefix]
  unfold CollatzPredecessorDensity.countBelow Erdos1135.Terras.natCount num
  rw [Nat.count_eq_card_filter_range]
  have e : ((range N).filter E) =
      (range N).filter (fun x => x ∈ CollatzPredecessorDensity.nonconvergentStarts) := by
    ext x
    rw [mem_filter,mem_filter,CollatzDensity.badMember];rfl
  rw [e]

theorem density {ε : ℝ} (v : 0<ε) :
    ∀ᶠ N : ℕ in atTop, 6*F-ε < (badPrefix N:ℝ)/N ∧ (badPrefix N:ℝ)/N < 8*F+ε := by
  simpa only [count,F] using NetBounds.density stable v

theorem lower {c L : ℕ} (h : ∀ N ≥ L, N ≤ c * badPrefix N) : 1 ≤ 8*c*F := by
  by_contra! w
  let ε := (1-8*c*F)/(c+1:ℝ)
  have p : 0 < ε := div_pos (sub_pos.mpr w) (by positivity)
  have q : (c:ℝ)*(8*F+ε)<1 := by
    have g : ε*(c+1:ℝ) = 1-8*c*F := div_mul_cancel₀ _ (by positivity)
    linarith only [g,p]
  obtain ⟨N,⟨a,b⟩,_,r⟩ := (((eventually_ge_atTop L).and (eventually_gt_atTop 0)).and (density p)).exists
  have u : (N:ℝ) ≤ c*(badPrefix N:ℝ) := by exact_mod_cast h N a
  rw [div_lt_iff₀ (by positivity)] at r
  linarith only [u,mul_le_mul_of_nonneg_left r.le (Nat.cast_nonneg (α:=ℝ) c),
    mul_lt_mul_of_pos_right q (by positivity : 0<(N:ℝ))]

theorem positive (a : ∃ x, E x) : 0 < F := by
  obtain ⟨c,L,h⟩ := CollatzDensity.density a
  by_contra! u
  linarith only [lower h,mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 8*(c:ℝ)) u]

theorem equivalent : F ≤ 0 ↔ ∀ x, 0<x → Converges x := by
  constructor
  · intro h x p
    by_contra e
    exact h.not_gt (positive ⟨x,p,e⟩)
  intro h
  have f : ∀ x, ¬E x := fun x a => a.2 (h x a.1)
  simp [F,net,part,f]

theorem minimum {k : ℕ} (p : 1 ≤ k) (l : ∀ x, 0<x → x < 2*2^(4*k) → Converges x)
    {ε : ℝ} (v : 0<ε) :
    ∀ᶠ N : ℕ in atTop, (badPrefix N:ℝ)/N < 8*StreamCost.tail k+ε := by
  have u : F ≤ StreamCost.tail k :=
    small p (fun x a => le_of_not_gt (fun w => a.2 (l x a.1 w)))
  filter_upwards [density v] with N a
  linarith only [a.2,u]
#print axioms equivalent
end
end NetBad
