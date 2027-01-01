import AllProducts
import HighTarget
noncomputable section
open RankAudit Q2Audit Filter Topology
namespace Assembly
variable {Y b : ℕ → ℕ}

theorem actual_orders (h : Tall Y b) :
    (∀ᶠ d in atTop, 0 < (highWindow Y b d).mass ∧
      ∀ y ∈ (highWindow Y b d).targets,
      Orders (large (cutoff d) ((highWindow Y b d).rows y))) ∧
    Tendsto (fun d => (highWindow Y b d).err
      (loss (highWindow Y b d) (cutoff d))) atTop (𝓝 0) ∧
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun d => failMass (highWindow Y b d) ε) atTop (𝓝 0) := by
  refine ⟨h.good.mono (fun d hd => ⟨hd.1, fun y hy =>
    retained (hd.2 y hy).1 (cut_ge _).le (hd.2 y hy).2⟩),?_,?_⟩
  · simp only [loss_eq]
    exact h.smooth
  · intro ε he
    apply (tendsto_add_atTop_iff_nat 1).mp
    exact typical (Y:=fun n => Y (n+1)) (X:=fun n => roof (Y (n+1)) (n+1))
      (b:=fun n => b (n+1)) h.shift h.shiftedRate he

#print axioms actual_orders
end Assembly
