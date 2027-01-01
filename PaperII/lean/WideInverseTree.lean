import SameSet
import Q1TopMass

/-! End-to-end statement on the original trees. No probabilistic inputs. -/
namespace Assembly
open RankAudit Q2Audit Filter Topology
variable {Y b : ℕ → ℕ}

theorem many_of_wide (h : Tall Y b) (w : Wide b) : Many (Y:=Y) (b:=b) := by
  intro K
  have wk := (w.comp (tendsto_add_atTop_nat 1)).eventually (eventually_ge_atTop K)
  filter_upwards [h.shift,wk,eventually_ge_atTop (8*K^2)] with n g a e
  change K ≤ n+1-b (n+1) at a
  have := g.band
  exact Q1Top.lower g e (by omega)

/-- Rank, core count, arbitrary multiset products and subset products,
all under the same source-weighted law with the original row counts. -/
theorem wide_inverse_tree (h : Tall Y b) (w : Wide b) :
    Conclusions Y b ∧
    Tendsto (fun d => (highWindow Y b d).err (fun y => (highWindow Y b d).c y-2/3))
      atTop (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun d => (highWindow Y b d).tail (totalError Y b d) ε) atTop (𝓝 0) := by
  have c := combine h (Q3Transfer.high_break h) (many_of_wide h w)
  exact ⟨c,coreLimit h c,sameSet h c⟩

theorem square_height : Conclusions (fun d => 2^(d^2)) (fun _ => 0) :=
  (wide_inverse_tree witness.1 witness.2).1

#print axioms wide_inverse_tree
#print axioms square_height
end Assembly
