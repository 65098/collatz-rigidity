-- Lean 4.30.0-rc2. External: IslandClean. Core: IslandArms.
import IslandClean
import IslandArms
namespace IslandTripleSeries
open IslandWindow IslandRules CrossScale GateTest WordCover PrimitiveRoots

def Triple (x : ℕ) := Clean x ∧
    (∀ i j, run (2*x) i ≠ run (2*x+1) j) ∧
    (∀ i j, run (2*x+1) i ≠ run (2*x+2) j) ∧
    (∀ i≤6, ∀ j≤6, run (2*x) i ≠ run (2*x+2) j)

theorem lift {x : ℕ} (h : 32≤x) (p : Clean x) : Triple x := by
  have c : Converges (2*x) ↔ Converges x := OrbitAnchor.shift x 1
  have z : Converges (2*x+2) ↔ Converges (x+1) := OrbitAnchor.shift (x+1) 1
  have f {a b i j : ℕ} (e : run a i=run b j) : Converges a ↔ Converges b := by
    unfold Converges
    rw [reach a i,reach b j,e]
  exact ⟨p,fun i j e => p.1.2 (c.symm.trans (f e)),
    fun i j e => p.1.2 (p.1.1.trans (z.symm.trans (f e).symm)),
    fun i u j v => IslandArms.apart p h i j u v⟩

theorem deep (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ¬Summable (fun h : ℕ => (block Triple h 1 : ℝ)/2^h) := by
  intro s
  apply IslandClean.deep bad
  apply (summable_nat_add_iff 5).mp
  refine ((summable_nat_add_iff 5).mpr s).congr ?_
  intro n
  have e : (fun t => 2^(n+5)≤t ∧ Triple t) = (fun t => 2^(n+5)≤t ∧ Clean t) := by
    funext t
    exact propext ⟨fun p => ⟨p.1,p.2.1⟩,fun p => ⟨p.1,lift (le_trans
      (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 5≤n+5)) p.1) p.2⟩⟩
  unfold block
  rw [e]
#print axioms deep
end IslandTripleSeries
