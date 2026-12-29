-- Lean 4.30.0-rc2. All parents, with a deletion threshold chosen after the cutoff.
import GuardTwinEnergy
import GuardHarmonicCost
namespace GuardTwinFar
open GuardTwinEnergy GuardSourceTower GuardBloomCost StripStopping GuardFastVisits ForestTwin
open GuardRatioHigh GuardWalkVolume Finset Classical GateTest
noncomputable section
variable (S : ℕ → Finset ℕ) (D : ActiveWalk.Budget)
def scores (A H : ℕ) := ∑ i∈range H, (∑ x∈S i, scoreAt S A i x H)/(2:ℝ)^(i+1)
theorem estimate {K : ℕ → ℕ → ℕ → ℕ} (sub : ∀ i, S i ⊆ ForestFast.fast K i) (A H : ℕ) :
    energy S H ≤ charge D (A+2) 0 * total S H + factor D * scores S A H := by
  rw [exchange]
  unfold GuardBloomCost.total scores
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  unfold mass
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,mul_comm _ ((S i).card:ℝ),
    ← nsmul_eq_mul,← sum_const,mul_sum,← sum_add_distrib,sum_div]
  apply sum_le_sum
  intro x m
  apply div_le_div_of_nonneg_right _ (by positivity)
  have reg := ForestFirst.reg (sub i m)
  have p := scoreBound S (fun j => (sub j).trans (ForestFirst.sub K j)) D
    (Finset.mem_range.mp (fitsPool i reg.1)) reg.2 (A:=A) (H:=H) le_rfl
  have l : after S i x H ≤ ForestReturn.volume S i x H :=
    sum_le_sum_of_subset_of_nonneg (fun _ b => mem_filter.mpr ⟨(mem_filter.mp b).1,(mem_filter.mp b).2.le⟩)
      (fun _ _ _ => by positivity)
  rw [div_le_iff₀ (by unfold fee; positivity)]
  apply (l.trans p).trans
  unfold charge
  exact le_of_eq (by ring)

variable (K : ℕ → ℕ → ℕ → ℕ) {F : ℕ → ℕ}
theorem sub (i : ℕ) : pool K F i ⊆ ForestFast.fast K i := by
  intro x m
  obtain ⟨p,q⟩ := mem_sdiff.mp (mem_inter.mp (mem_sdiff.mp m).1).1
  exact mem_sdiff.mpr ⟨p,fun e => q (mem_union.mpr (.inl e))⟩

theorem lower (A H : ℕ) : total (pool K F) H ^2 ≤
    4*capital D*((charge D (A+2) 0 + 1)*total (pool K F) H +
      factor D*scores (pool K F) A H) := by
  apply (square _ D (ForestTwinHarmonic.fits K) H).trans
  apply mul_le_mul_of_nonneg_left _ (by have := positive D;positivity)
  linarith only [estimate _ D (sub K (F:=F)) A H]

theorem moving {A H : ℕ}
    (a : 8*capital D*(charge D (A+2) 0+1) ≤ total (pool K F) H) :
    total (pool K F) H ^2 ≤ 8*capital D*factor D*scores (pool K F) A H := by
  have t : 0≤total (pool K F) H := sum_nonneg fun _ _ => by unfold mass;positivity
  linarith only [lower D K (F:=F) A H,mul_le_mul_of_nonneg_right a t]
open Filter
theorem criterion (v : IslandPortIterLog.Valid F)
    (p : ∃ᶠ H in atTop, ∃ A : ℕ,
      8*capital D*(A:ℝ) ≤ total (pool K F) H ∧
      16*capital D*factor D*scores (pool K F) A H ≤ total (pool K F) H ^2) :
    CollatzGoal.FinalBound := by
  apply CollatzGoal.criterion.mp
  intro x l
  by_contra z
  have a := ForestTwin.survives ⟨x,l,z⟩ K v
  let B := 16*capital D*(charge D 2 0+1)
  apply a
  apply summable_of_sum_range_le (c:=B) (fun _ => by unfold mass;positivity)
  intro N
  obtain ⟨H,⟨A,t,r⟩,m⟩ := (p.and_eventually (eventually_ge_atTop N)).exists
  have u : total (pool K F) N ≤ total (pool K F) H :=
    sum_le_sum_of_subset_of_nonneg (range_mono m) (fun _ _ _ => by unfold mass;positivity)
  apply u.trans
  have b := lower D K (F:=F) A H
  have g : 0≤total (pool K F) H := sum_nonneg fun _ _ => by unfold mass; positivity
  by_contra! n
  have bp : 0 ≤ B := by
    have d : 0 ≤ D.B := by linarith [D.pos]
    have c := positive D
    unfold B charge
    rw [mul_zero,add_zero]
    positivity
  have e := mul_lt_mul_of_pos_right n (bp.trans_lt n)
  unfold B charge at e b
  push_cast at *
  linarith only [mul_le_mul_of_nonneg_right t g,b,r,e]
#print axioms estimate
#print axioms lower
#print axioms moving
#print axioms criterion
end
end GuardTwinFar
