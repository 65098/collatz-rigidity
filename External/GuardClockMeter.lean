-- Lean 4.30.0-rc2. Uniform error in T,L; all remaining mass below 3T/5.
import GuardClockExit
namespace GuardClockMeter
open GuardClockWall GuardClockExit GuardArmStrip GuardClockTail PrimitiveRoots
open GateTest GuardRunStack Filter WordCover Classical
noncomputable section

def fee (m : ℕ) := rate (fun h x => breach h (m+x) h)
def loss : ℝ := (∑' h, fee 0 h)+(∑' h, fee 1 h)
def remain (T L h x : ℕ) := (2^h≤x ∧ Strip T L x) ∧ Both h x
def cost (T L H : ℕ) := ∑ h ∈ Finset.range H, rate (remain T L) h

theorem row (T L h : ℕ) : rate (fun h x => 2^h≤x ∧ Strip T L x) h ≤
    fee 0 h+fee 1 h+rate (remain T L) h := by
  let P := fun x => 2^h≤x ∧ Strip T L x
  have a := GuardRunPack.split P (fun x => breach h (0+x) h) (2*2^h)
  have b := GuardRunPack.split (fun x => P x ∧ ¬breach h (0+x) h)
    (fun x => breach h (1+x) h) (2*2^h)
  have g := a.trans (Nat.add_le_add (le_refl _) b)
  unfold fee rate
  rw [← add_div,← add_div,← Nat.cast_add,← Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  unfold remain
  simpa only [P,remain,Both,Good,zero_add,add_comm 1,and_assoc,add_assoc] using g

theorem bounded (T L H : ℕ) : mass T L H≤loss+cost T L H := by
  apply le_trans (Finset.sum_le_sum (s:=Finset.range H) (fun h _ => row T L h))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  apply add_le_add _ le_rfl
  exact add_le_add ((paid 0).sum_le_tsum _ (fun _ _ => by unfold fee rate;positivity))
    ((paid 1).sum_le_tsum _ (fun _ _ => by unfold fee rate;positivity))

def cap (T : ℕ) := max 128 (3*T/5+1)

theorem vanish {T h L : ℕ} (l : cap T≤h) : rate (remain T L) h=0 := by
  unfold cap at l
  have v : tally (remain T L h) (2*2^h)=0 := by
    apply Nat.eq_zero_of_le_zero
    apply FloorUnion.cover _ (fun _ _ => False)
    · rintro x _ ⟨⟨w,q⟩,b⟩
      have := stripTime (by omega : 128≤h) w b q
      omega
    intro j u;omega
  unfold rate;rw [v];simp

theorem small (T L : ℕ) : total T L≤loss+cost T L (cap T) := by
  apply le_trans (bounded T L (T+2))
  apply add_le_add le_rfl
  by_cases h : T+2≤cap T
  · exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono h) (fun _ _ _ => by unfold rate;positivity)
  exact le_of_eq (Finset.sum_subset (Finset.range_mono (le_of_not_ge h))
    (fun _ _ u => vanish (le_of_not_gt (mt Finset.mem_range.mpr u)))).symm

theorem survives (bad : ∃ x, 0<x ∧ ¬Converges x) (C : ℝ) :
    ∀ᶠ T in atTop, ∀ L, C<cost T L (cap T) := by
  filter_upwards [uniform bad (loss+C)] with T a
  intro L
  exact lt_of_add_lt_add_left ((a L).trans_le (small T L))

theorem criterion : (∀ x, 0<x → Converges x) ↔
    ∃ C : ℝ, ∃ᶠ T in atTop, ∃ L, cost T L (cap T)≤C := by
  constructor
  · intro all
    refine ⟨0,Eventually.frequently ?_⟩
    filter_upwards [eventually_ge_atTop 128] with T z
    obtain ⟨L,g⟩ := (extinct all T).exists
    refine ⟨L,le_trans ?_ g.le⟩
    unfold total
    have m : cost T L (cap T)≤cost T L (T+2) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by unfold cap;omega : cap T≤T+2))
        (fun _ _ _ => by unfold rate;positivity)
    apply m.trans
    apply Finset.sum_le_sum
    intro h _
    unfold rate
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    unfold tally
    apply HubVariance.mono
    intro x _
    by_cases b : remain T L h x
    · simp [bit,b,b.1]
    simp [bit,b]
  rintro ⟨C,g⟩ x p
  by_contra a
  exact g ((survives ⟨x,p,a⟩ C).mono fun _ u ⟨_,b⟩ => not_le_of_gt (u _) b)

#print axioms small
#print axioms survives
#print axioms criterion
end
end GuardClockMeter
