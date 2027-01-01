import RegimeWitness
noncomputable section
namespace Assembly
open RankAudit Q2Audit Filter Topology

def totalError (Y b : ℕ → ℕ) (d y : ℕ) : ℝ :=
  let w := highWindow Y b d
  |loss w (cutoff d) y| + |w.r y-2/3| + |w.c y-2/3| +
    |bits (w.rows y)/w.n y-exponent|

theorem sameSet {Y b : ℕ → ℕ} (h : Tall Y b) (c : Conclusions Y b) (ε : ℝ) (e : 0 < ε) :
    Tendsto (fun d => (highWindow Y b d).tail (totalError Y b d) ε) atTop (𝓝 0) := by
  apply to_probability _ _ _ _ e
  have u := ((c.2.1.add c.2.2.1).add (coreLimit h c)).add c.2.2.2.1
  simp only [zero_add] at u
  refine u.congr (fun d => ?_)
  dsimp only [deviation,Window.err,totalError]
  simp only [← Window.cost_add]
  congr 1
  funext y
  conv_rhs => rhs; rw [abs_of_nonneg (by positivity)]
  ring
#print axioms sameSet
