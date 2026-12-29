-- Lean 4.30.0-rc2. StripPreSeries plus endpoint menus, separately chosen clocks for each shell.
import GuardMeterUniform
import StripPreSeries
namespace GuardMeterMask
open GuardMeterRoots GuardMeterDebit GuardArmStrip GuardRunStack GuardMeterCut
open PrimitiveRoots WordCover Finset Classical Filter
noncomputable section

def keep (T L : ℕ) (A B : Sheet) (h x : ℕ) :=
  remain T L A B h x ∧ x∉StripPreSeries.reject h
def tax (h : ℕ) := penalty h + StripPreSeries.frac StripPreSeries.reject h
def base : ℝ := ∑' h,tax h
theorem finiteTax : Summable tax := GuardMeterCut.summable.add StripPreSeries.full

theorem one (T L h : ℕ) {A B : Sheet} (a : Allowed A) (b : Allowed B) :
    rate (fun j x => 2^j≤x ∧ Strip T L x) h ≤ tax h + rate (keep T L A B) h := by
  apply (GuardMeterCut.row T L h a b).trans
  unfold tax
  rw [add_assoc]
  apply add_le_add le_rfl
  unfold rate StripPreSeries.frac
  rw [←add_div,←Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  rw [tallyEq,tallyEq]
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  intro x X
  obtain ⟨l,r⟩ := mem_filter.mp X
  by_cases e : x∈StripPreSeries.reject h
  · exact mem_union_left _ e
  exact mem_union_right _ (mem_filter.mpr ⟨l,r,e⟩)

def raw (T L : ℕ → ℕ) (H : ℕ) :=
  ∑ h∈range H,rate (fun j x => 2^j≤x ∧ Strip (T h) (L h) x) h
def score (T L : ℕ → ℕ) (A B : Sheet) (H : ℕ) :=
  ∑ h∈range H,rate (keep (T h) (L h) A B) h

theorem upper (T L : ℕ → ℕ) (H : ℕ) {A B : Sheet} (a : Allowed A) (b : Allowed B) :
    raw T L H ≤ base + score T L A B H := by
  apply (sum_le_sum (s:=range H) (fun h _ => one (T h) (L h) h a b)).trans
  rw [sum_add_distrib]
  apply add_le_add _ le_rfl
  apply finiteTax.sum_le_tsum
  intro i _
  unfold tax StripPreSeries.frac penalty
  split
  · positivity
  · unfold charge rate fee;positivity

theorem common (T L H : ℕ) {A B : Sheet} (a : Allowed A) (b : Allowed B) :
    mass T L H ≤ base + score (fun _ => T) (fun _ => L) A B H :=
  upper _ _ H a b
#print axioms common
#print axioms upper
end
end GuardMeterMask
