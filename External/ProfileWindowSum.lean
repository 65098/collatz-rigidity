import ProfileWindow

/-! Sum over the full, possibly infinite, window at each time. -/
namespace ProfileWindow
open scoped Classical
open Finset StreamEdge PeriodMoment Filter Topology
noncomputable section

def cut (j : ℕ) (f : ℕ → ℝ) (x : ℕ) : ℝ := if window j x then f x else 0
def error (j : ℕ) := cut j (fun x => |v j x-mass x|)

theorem integrate {j : ℕ} {f : ℕ → ℝ} {C : ℝ} (a : ∀ x, 0≤f x)
    (h : ∀ A : Finset ℕ, (∀ x ∈ A, window j x) → ∑ x ∈ A, f x ≤ C) :
    Summable (cut j f) ∧ (∑' x, cut j f x) ≤ C := by
  have p (x : ℕ) : 0 ≤ cut j f x := by unfold cut; split; exact a x; exact le_rfl
  have q (A : Finset ℕ) : ∑ x ∈ A, cut j f x ≤ C := by
    unfold cut
    rw [←sum_filter]
    exact h _ (fun _ m => (mem_filter.mp m).2)
  exact ⟨summable_of_sum_le p q,Real.tsum_le_of_sum_le p q⟩

theorem entry (j : ℕ) : Summable (error j) ∧ (∑' x, error j x) ≤ price j :=
  integrate (fun _ => abs_nonneg _) (fun _ => total)

theorem vSum (j : ℕ) : Summable (cut j (v j)) ∧
    (∑' x, cut j (v j) x) ≤ price j + (64*(j:ℝ)+800*(9/16:ℝ)^j) :=
  integrate (v_nonneg j) (fun _ => vBound)

theorem errorPaid : Summable (fun j => ∑' x, error j x) :=
  Summable.of_nonneg_of_le (fun j => tsum_nonneg (fun x => by
    unfold error cut
    split <;> positivity)) (fun j => (entry j).2) paid

theorem vanish : Tendsto (fun j => ∑' x, error j x) atTop (𝓝 0) :=
  errorPaid.tendsto_atTop_zero

#print axioms entry
#print axioms vSum
#print axioms errorPaid
#print axioms vanish
end
end ProfileWindow
