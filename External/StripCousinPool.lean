-- Lean 4.30.0-rc2, ForestTwinCost. The no-early-meeting test even for all digit cousins
-- is compatible with the full divergent mass forced by a counterexample.
import StripMultiAnchor
import ForestTwinCost
namespace StripCousinPool
open StripMultiAnchor GuardSourceTower CrossScale Classical
noncomputable section
variable (K : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ)
def pool (j : ℕ) := ForestTwin.pool K A j \ removed j

theorem survives (bad : ∃ x, 0<x ∧ ¬GateTest.Converges x)
    (v : IslandPortIterLog.Valid A) : ¬Summable (mass (pool K A)) :=
  ForestRich.remove (ForestTwin.survives bad K v) cost

theorem delay {j k b y m t z : ℕ} (p : y∈pool K A j) (a : k≤j)
    (l : 96≤j-k) (w : j≤(j-k)^8) (q : b≤k) (r : 95*b≤j-k)
    (u : z<2^(k+1)) (h : z%2^(k-b+1)=y%2^(k-b+1))
    (g : m≤j+1+(j-k+b)) (d : t+(j+1+(j-k+b)-m)<2^((j-k+b)/96)) :
    run y m≠run z t := by
  obtain ⟨e,x⟩ := Finset.mem_sdiff.mp p
  have f := (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp e).1).1).1
  exact cousins (Finset.mem_range.mp (GuardBloomCost.fitsPool _ f)) a l w x q r u h g d

theorem simultaneous (bad : ∃ x, 0<x ∧ ¬GateTest.Converges x)
    (v : IslandPortIterLog.Valid A) (Z L : Plans) :
    ¬Summable (mass (fun j => pool K A j \ StripAnchor.loss (windows Z L) j)) :=
  ForestRich.remove (survives K A bad v) (paid Z L)

#print axioms survives
#print axioms delay
#print axioms simultaneous
end
end StripCousinPool
