import EndToEnd
namespace MeterIntent
open Filter StripMinimum GuardArmStrip IntentAudit GuardArmMeter WordCover
noncomputable section
def floorAll (T : ℕ) := ∑ h ∈ Finset.range (T+2), limitRow T h

theorem monotone : Monotone floorAll := by
  intro T U l
  unfold floorAll
  refine (Finset.sum_le_sum (g:=limitRow U) ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    (fun _ _ _ => by unfold limitRow;positivity))
  intro h _
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply HubVariance.mono
  intro x _
  by_cases e : 2^h≤x ∧ OpenEdge T x
  · have b : 2^h≤x ∧ OpenEdge U x :=
      ⟨e.1,stays ((Nat.two_pow_pos h).trans_le e.1) l e.2.1,e.2.2⟩
    simp [bit,e,b]
  simp [bit,e]

theorem prefixPass (C U : ℕ) : (∃ L, pass C U L=true) ↔
    ∀ᶠ L in atTop, ∀ T≤U, pass C T L=true := by
  constructor
  · rintro ⟨L,h⟩
    have g : floorAll U ≤ C :=
      le_trans ((full_minimum U).2 ⟨L,rfl⟩) ((passEq _ _ _).mp h)
    have e : ∀ᶠ M in atTop, ∀ T≤U, total T M=floorAll T := by
      clear g h
      induction U with
      | zero =>
        filter_upwards [full_settled 0 2] with M w T b
        rw [show T=0 by omega]
        exact w
      | succ U ih =>
        filter_upwards [ih,full_settled (U+1) (U+1+2)] with M w z T b
        rcases eq_or_lt_of_le b with rfl|r
        · exact z
        exact w _ (by omega)
    filter_upwards [e] with M w T l
    apply (passEq _ _ _).mpr
    rw [w T l]
    exact (monotone l).trans g
  · intro h
    obtain ⟨L,q⟩ := h.exists
    exact ⟨L,q U le_rfl⟩

theorem finiteOnly (U : ℕ) : ∃ C, ∀ L, ∀ T≤U, pass C T L=true := by
  refine ⟨U+2,?_⟩
  intro L T l
  have row (h n : ℕ) : GuardArmMeter.count T L h n ≤ n-2^h := by
    induction n with
    | zero => simp [GuardArmMeter.count]
    | succ n ih =>
      rw [GuardArmMeter.count]
      split <;> omega
  have m (h : ℕ) : meter T L (h+1) ≤ (h+1)*2^h := by
    induction h with
    | zero => simpa [meter] using row 0 2
    | succ h ih =>
      have a := row (h+1) (2*2^(h+1))
      rw [meter,pow_succ]
      rw [pow_succ] at a
      have b : GuardArmMeter.count T L (h+1) (2*(2^h*2)) ≤ 2^h*2 := by omega
      nlinarith
  unfold GuardArmMeter.pass
  exact decide_eq_true ((m (T+1)).trans (Nat.mul_le_mul_right _ (by omega)))

theorem fixed :
    EndToEnd.Standard ↔ ∃ C, ∀ U, ∀ᶠ L in atTop, ∀ T≤U, pass C T L=true := by
  rw [EndToEnd.convert,CollatzGoal.criterion]
  constructor
  · rintro ⟨C,g⟩
    refine ⟨C,fun U => ?_⟩
    obtain ⟨V,l,h⟩ := g U
    exact ((prefixPass C V).mp h).mono (fun _ w T t => w T (t.trans l))
  rintro ⟨C,g⟩
  exact ⟨C,fun U => ⟨U,le_rfl,(prefixPass C U).mpr (g U)⟩⟩
#print axioms monotone
#print axioms prefixPass
#print axioms finiteOnly
#print axioms fixed
end
end MeterIntent
