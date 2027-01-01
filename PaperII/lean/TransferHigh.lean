import TransferBreak
import Q1SyncMaskCost
import HighTarget
namespace Q3Transfer
open RankAudit RankAudit.Clock Finset Q2Audit Real Filter Topology
open scoped Classical
noncomputable section
variable {Y b : ℕ → ℕ}

theorem roofCap (Y d : ℕ) : 3^d*roof Y d ≤ 2^(2*d)*Y := by
  rw [pow_mul,show (2:ℕ)^2=4 by rfl]
  exact Nat.mul_div_le _ _

theorem high_break (h : Tall Y b) :
    Tendsto (fun d => (highWindow Y b d).breakCost) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  exact breaks_zero (Y:=fun n => Y (n+1)) (X:=fun n => roof (Y (n+1)) (n+1))
    (b:=fun n => b (n+1)) h.shift (Eventually.of_forall fun _ => roofCap _ _)

theorem high_early (h : Tall Y b) (t : ℕ) :
    Tendsto (fun d => Q1Sync.earlyCost (highWindow Y b d) t) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  exact earlyLimit (Ys:=fun n => Y (n+1)) (Xs:=fun n => roof (Y (n+1)) (n+1))
    (bs:=fun n => b (n+1)) h.shift t

theorem high_cap (h : Tall Y b) :
    Tendsto (fun d => capCost (Y d) (roof (Y d) d) (b d) d) atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine tendsto_const_nhds.squeeze' Regime.tendDecay ?_ (h.shift.mono fun _ a => capBound a)
  exact Eventually.of_forall fun _ => Window.cost_nonneg fun _ _ => Nat.cast_nonneg _

theorem paid_le (Y X b d t : ℕ) :
    paid Y X b d t t ≤ 2*earlyCost Y X b d t + capCost Y X b d +
      Q1Sync.topCost (shell Y X b d) d + 2*listCost Y X b d t (Q1Sync.mask t) := by
  have e : Q1Sync.codeCost (shell Y X b d) t (Q1Sync.mask t) =
      listCost Y X b d t (Q1Sync.mask t) := Q1Sync.indicator _ _ _
  rw [←e]
  unfold paid earlyCost capCost Q1Sync.topCost Q1Sync.codeCost
  rw [←Q1Sync.scale,←Q1Sync.scale,←Window.cost_add,←Window.cost_add,←Window.cost_add]
  apply Window.cost_mono
  intro y _
  let T := tree y X b d
  have a : addLoss T y t t ⊆ Q1Sync.marked (Q1Sync.mask t) t T := by
    intro x hx
    obtain ⟨m,p⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_sdiff.mp m).1,mem_union_left _ p⟩
  have j : divLoss T y t t ⊆ Q1Sync.marked (Q1Sync.mask t) t T := by
    intro x hx
    obtain ⟨m,dv,p⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_sdiff.mp m).1,Q1Sync.mem_mask_div dv p⟩
  have v : RankAudit.Clock.charge T y X d t t ≤
      2*(early T y t).card+(cap T X).card+(top T y d).card+
        2*(Q1Sync.marked (Q1Sync.mask t) t T).card := by
    have := card_le_card a
    have := card_le_card j
    unfold RankAudit.Clock.charge
    omega
  exact_mod_cast v
end
end Q3Transfer
#print axioms Q3Transfer.high_break
#print axioms Q3Transfer.high_early
#print axioms Q3Transfer.paid_le
