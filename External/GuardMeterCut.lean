-- Lean 4.30.0-rc2. All windows, no hypothesis on convergence or density.
import GuardMeterDebit
namespace GuardMeterCut
open GuardMeterRoots GuardMeterDebit GuardArmMeter GuardArmStrip GuardRunStack
open PrimitiveRoots WordCover Finset Classical Filter
noncomputable section

def penalty (h : ℕ) : ℝ := if h<4096 then 2 else charge h
theorem summable : Summable penalty := by
  apply (summable_nat_add_iff 4096).mp
  simpa only [penalty,show ∀ i : ℕ, ¬i+4096<4096 by intro;omega,if_false] using
    ((summable_nat_add_iff 4096).mpr finiteCharge)

abbrev Sheet := ℕ → Menu
def Allowed (A : Sheet) := ∀ h,Legal h (A h)
def remain (T L : ℕ) (A B : Sheet) (h x : ℕ) :=
  4096≤h ∧ 12*h<5*T ∧ rest h (fun i => 2^h≤ i ∧ Strip T L i) (A h) (B h) x
def score (T L : ℕ) (A B : Sheet) :=
  ∑ h ∈ range (T+2), rate (remain T L A B) h
def fixed : ℝ := ∑' h,penalty h

theorem row (T L h : ℕ) {A B : Sheet} (a : Allowed A) (b : Allowed B) :
    rate (fun j x => 2^j≤x ∧ Strip T L x) h≤penalty h+rate (remain T L A B) h := by
  by_cases v : h<4096
  · have le (P : ℕ → Prop) (N : ℕ) : tally P N≤N := by
      rw [tallyEq];exact (card_le_card (filter_subset ..)).trans (card_range _).le
    rw [penalty,if_pos v]
    unfold rate
    apply le_add_of_le_of_nonneg _ (by positivity)
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast le _ _
  rw [penalty,if_neg v]
  apply (debit (le_of_not_gt v) (fun x => 2^h≤x ∧ Strip T L x) (a h) (b h)).trans
  apply add_le_add le_rfl
  unfold rate
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  rw [tallyEq,tallyEq]
  apply card_le_card
  intro x X
  obtain ⟨l,r⟩ := mem_filter.mp X
  have g := GuardClockRestartFinal.late (le_of_not_gt v)
    (not_not.mp fun f => r.2.1 (Or.inl f)) r.1.1 r.1.2
  exact mem_filter.mpr ⟨l,le_of_not_gt v,g,r⟩

theorem upper (T L : ℕ) {A B : Sheet} (a : Allowed A) (b : Allowed B) :
    total T L≤fixed+score T L A B := by
  apply (sum_le_sum (s:=range (T+2)) (fun h _ => row T L h a b)).trans
  rw [sum_add_distrib]
  apply add_le_add _ le_rfl
  apply summable.sum_le_tsum
  intro i _
  unfold penalty
  split
  · norm_num
  · unfold charge rate fee;positivity

theorem through (C : ℝ)
    (small : ∀ H : ℕ, ∃ T≥H, ∃ L A B, Allowed A ∧ Allowed B ∧ score T L A B≤C) :
    ∃ K : ℕ, ∀ H : ℕ, ∃ T≥H, ∃ L : ℕ, pass K T L=true := by
  obtain ⟨K,k⟩ := exists_nat_gt (fixed+C)
  refine ⟨K,fun H => ?_⟩
  obtain ⟨T,t,L,A,B,a,b,g⟩ := small H
  exact ⟨T,t,L,(passEq _ _ _).mpr ((upper T L a b).trans ((add_le_add le_rfl g).trans k.le))⟩
#print axioms upper
#print axioms through
end
end GuardMeterCut
