import WeightedBits
import TopLimit
noncomputable section
namespace Assembly
open RankAudit Q2Audit Filter Topology
open scoped Classical

def joint (w : Window) (ε : ℝ) :=
  w.cost fun y => if bad (w.rows y) ε ∨ ε ≤ |w.r y-2/3| ∨
    ε ≤ |bits (w.rows y)/w.n y-exponent| then w.n y else 0

def Conclusions (Y b : ℕ → ℕ) :=
  (∀ᶠ d in atTop, 0 < (highWindow Y b d).mass ∧
    ∀ y ∈ (highWindow Y b d).targets,
    Orders (large (cutoff d) ((highWindow Y b d).rows y))) ∧
  Tendsto (fun d => (highWindow Y b d).err
      (loss (highWindow Y b d) (cutoff d))) atTop (𝓝 0) ∧
  Tendsto (fun d => (highWindow Y b d).err
      (fun y => (highWindow Y b d).r y - 2/3)) atTop (𝓝 0) ∧
  Tendsto (fun d => deviation (highWindow Y b d)) atTop (𝓝 0) ∧
  ∀ ε : ℝ, 0 < ε → Tendsto (fun d => joint (highWindow Y b d) ε) atTop (𝓝 0)

theorem combine {Y b : ℕ → ℕ} (h : Tall Y b)
    (br : Tendsto (fun d => (highWindow Y b d).breakCost) atTop (𝓝 0))
    (m : Many (Y:=Y) (b:=b)) : Conclusions Y b := by
  have early (l : ℕ) : Tendsto (fun d => Q1Sync.earlyCost (highWindow Y b d) l) atTop (𝓝 0) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    exact Q3Transfer.earlyLimit (Ys:=fun n => Y (n+1)) (Xs:=fun n => roof (Y (n+1)) (n+1))
      (bs:=fun n => b (n+1)) h.shift l
  have ho := Q1Sync.holes_zero Y (fun d => roof (Y d) d) b id early (topZero h m) br
  obtain ⟨o,l,f⟩ := actual_orders h
  have r := h.wide br ho
  have a := actual_bits h br ho
  refine ⟨o,l,r,a,?_⟩
  intro ε e
  let w := highWindow Y b
  have up := ((f ε e).add (to_probability w (fun d y => (w d).r y-2/3) r ε e)).add
    (to_probability w (fun d y => bits ((w d).rows y)/(w d).n y-exponent) a ε e)
  simp only [zero_add] at up
  apply squeeze_zero _ _ up
  · intro d
    apply Window.cost_nonneg
    intro y _
    split
    · exact Window.n_nonneg _ _
    · exact le_rfl
  · intro d
    change joint (w d) ε ≤ failMass (w d) ε + (w d).tail _ ε + (w d).tail _ ε
    unfold failMass Window.tail joint
    rw [← Window.cost_add,← Window.cost_add]
    apply Window.cost_mono
    intro y _
    have p := (w d).n_nonneg y
    split_ifs <;> first | linarith | tauto
#print axioms combine
