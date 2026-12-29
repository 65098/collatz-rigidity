import CapResidueSum
import CapPrefixGap

namespace CapResidue
open Finset UnitWord UnitBudgetWords StreamEdge UnitBudget

theorem total {V i n y M : ℕ} (E : Finset ℕ) (m : 0<M) (l : 32 ≤ i)
    (a : n=UnitBudget.depth i ∨ n=UnitBudget.depth i+1) :
    op (bad (CapPrefix.table V i n) y M E) (rho 0) y ≤
      (9*(n:ℝ)+1)*(E.card * (4*(2:ℝ)^500/M + (2:ℝ)^500/3^(n/8))) + (1/2:ℝ)^n :=
  linear (V:=V) E m (by positivity) (by positivity)
    (fun _ hw => (mem_filter.mp hw).1) (fun _ hw => CapPrefix.shape l a hw)

#print axioms total
end CapResidue
