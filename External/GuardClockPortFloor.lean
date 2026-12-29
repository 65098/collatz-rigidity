-- Lean 4.30.0-rc2. Actual fractional covers at each shell, no endpoint independence.
import GuardClockPortCost
import GuardClockOneBand
import IslandPortTower
namespace GuardClockPortFloor
open GuardClockBands GuardClockMeshCut GuardClockOneBand StripMesh GateTest Filter Classical
open IslandPortTower IslandLadderLog GuardRunStack PrimitiveRoots WordCover
noncomputable section

def fraction {h : ℕ} (c : Cover h) := mass c / (2:ℝ)^(7*step h)
def quoteAt {h : ℕ} (c : Cover h) :=
  GuardClockPortCost.bill h (step h) (root h) (fraction c)

theorem conversion : ∃ C : ℝ, 0≤C ∧ ∀ h, Ready h → ∀ c : Cover h,
    rate src h ≤ C*quoteAt c := by
  obtain ⟨C,p,w⟩ := GuardClockPortCost.priced
  refine ⟨C,p,fun h r c => ?_⟩
  have u := r.1
  have a : h=depth h+8*step h := by unfold depth;omega
  have f : 1≤step h := Nat.mul_pos (by decide : 0<32768) (Nat.succ_pos _)
  have j : 1≤root h := Nat.sqrt_le_sqrt (by omega : 1≤depth h+step h)
  have l : root h^2≤depth h+step h := by rw [pow_two];exact Nat.sqrt_le _
  refine w _ _ _ _ a r.2 j l ⟨c.w,c.u,c.Y,c.Z,c.pos,c.nonneg,?_,?_⟩
  · change mass c ≤ _
    unfold fraction
    rw [mul_div_cancel₀ _ (by positivity)]
  exact fun x v g y z t => c.hit y z ⟨x,v,g,t⟩

theorem upper : ∃ C : ℝ, 0<C ∧ ∀ h≥2, rate src h ≤ C*price h := by
  obtain ⟨C,p,w⟩ := rowBound
  refine ⟨C,p,fun h l => ?_⟩
  have e : ∀ᶠ U in atTop, StripMinimum.limitRow U h=LeakSeries.term h := by
    filter_upwards [GuardArmStrip.same h,GuardArmStrip.same (h+1),eventually_ge_atTop h] with U r s t
    obtain ⟨M,u⟩ := (UniformMinimum.uniform U).exists
    have y := (u h (by omega)).symm.trans (r M)
    have z := (u (h+1) (by omega)).symm.trans (s M)
    rwa [Finset.sum_range_succ,Finset.sum_range_succ,y,add_right_inj] at z
  obtain ⟨U,u⟩ := e.exists
  apply le_trans _ (w U h l)
  rw [u]
  unfold rate LeakSeries.term OrbitPower.shell
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr;unfold tally
  apply HubVariance.mono
  intro x _
  by_cases q : src h x
  · simp [bit,q,q.1]
  simp [bit,q]

theorem clipped (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ δ : ℝ, 0<δ ∧ ∃ K : ℕ, ∀ k≥K, Good k → ∀ c : ∀ i, Cover i,
      δ ≤ ∑ h ∈ zone k, min (price h) (quoteAt (c h)) := by
  obtain ⟨C,p,w⟩ := conversion
  obtain ⟨B,b,f⟩ := upper
  obtain ⟨ε,e,g⟩ := StripMesh.forced bad
  obtain ⟨N,a⟩ := eventually_atTop.mp g
  obtain ⟨R,r⟩ := eventually_atTop.mp ready
  obtain ⟨J,u⟩ := eventually_atTop.mp ((tendsto_sum_nat_add (rate PortPair.exceptional)).eventually
    (gt_mem_nhds (show (0:ℝ)<ε/2 by linarith)))
  let D := B+C
  have dp : 0<D := by unfold D;linarith
  refine ⟨ε/2/D,by positivity,N+R+J+2,fun k l t c => ?_⟩
  have lo : ε ≤ ∑ h ∈ zone k, LeakSeries.term h := by
    unfold zone;rw [Finset.sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
    exact a k (by omega) t
  have s : (∑ i ∈ zone k, rate PortPair.exceptional i)<ε/2 := by
    unfold zone
    rw [Finset.sum_Ico_eq_sum_range]
    simp_rw [add_comm (k+1)]
    exact lt_of_le_of_lt (((summable_nat_add_iff (k+1)).mpr PortPair.paid).sum_le_tsum _
      (fun _ _ => by unfold rate;positivity)) (u _ (by omega))
  have z : (∑ h ∈ zone k, LeakSeries.term h) ≤ ∑ h ∈ zone k,
      (rate PortPair.exceptional h + D*min (price h) (quoteAt (c h))) := by
    apply Finset.sum_le_sum
    intro h m
    have := (Finset.mem_Ico.mp m).1
    apply (IslandPortTower.split h).trans
    apply add_le_add le_rfl
    rw [mul_min_of_nonneg _ _ dp.le]
    apply le_min
    · exact (f h (by omega)).trans (mul_le_mul_of_nonneg_right
        (by unfold D;linarith) (by unfold price;positivity))
    have q : 0≤quoteAt (c h) := by
      have : 0≤mass (c h) := add_nonneg (Finset.sum_nonneg fun _ _ => (c h).pos _)
        (Finset.sum_nonneg fun _ _ => (c h).nonneg _)
      unfold quoteAt GuardClockPortCost.bill fraction;positivity
    exact (w h (r h (by omega)) (c h)).trans (mul_le_mul_of_nonneg_right (by unfold D;linarith) q)
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at z
  rw [div_le_iff₀ dp,mul_comm]
  linarith

#print axioms conversion
#print axioms clipped
end
end GuardClockPortFloor
