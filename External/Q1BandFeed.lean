-- Lean 4.30.0-rc2. Use the bridge names Q1HitBand, Q1HitClock and PeriodSources.
import Q1HitBand
import PeriodSources

/-! Each shell of ready sources pays at its actual first odd clock,
with only the fixed loss from stripping leading even steps. -/
namespace Q1BandFeed
open Finset Classical CrossScale Clock24 Q1Retention Q1HitBand PeriodMoment
open Q2ReadyMass PeriodPropagation
noncomputable section

def clocks (x A B : ℕ) :=
  (range (Q1HitClock.lag x + 241*B/100 + 1)).filter (Inside x A B)

def rows (x A B : ℕ) := (sources x (2^B)).filter (fun z => 2^A ≤ z)

theorem earlier (z t i : ℕ) (l : i<odds z t) :
    ∃ s<t, run z s = S^[i] (oddPart z) := by
  induction t with
  | zero => simp [odds] at l
  | succ t ih =>
    by_cases a : i < odds z t
    · obtain ⟨s,d,e⟩ := ih a
      exact ⟨s,by omega,e⟩
    rw [odds] at l
    have e : i=odds z t ∧ run z t%2=1 := by omega
    exact ⟨t,by omega,by rw [e.1,← Q3ShellOdd.project,od _ e.2]⟩

theorem firstOdd {x A B y : ℕ} (o : x%2=1) (u : y∈(rows x A B).image oddPart) :
    y%2=1 ∧ ∃ j∈clocks x A B, S^[j] y=x ∧ ∀ i<j, S^[i] y≠x := by
  obtain ⟨z,m,rfl⟩ := mem_image.mp u
  obtain ⟨v,a⟩ := mem_filter.mp m
  obtain ⟨w,r,h⟩ := memInitial.mp v
  obtain ⟨p,b⟩ := mem_Ico.mp w
  change ∃ t, run z t=x at h
  have g := Q1HitClock.first p r b h
  refine ⟨(description _ p).2.1,odds z (Nat.find h),
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le g.2),dyadic r h a b⟩,?_,?_⟩
  · rw [← Q3ShellOdd.project,Nat.find_spec h,od x o]
  intro i l e
  obtain ⟨s,d,k⟩ := earlier _ _ _ l
  exact Nat.find_min h d (k.trans e)

theorem selective (x : ℕ) (A J : Finset ℕ) (o : x%2=1)
    (p : ∀ y∈A, y%2=1 ∧ ∃ j∈J, S^[j] y=x ∧ ∀ i<j, S^[i] y≠x) :
    saved * (∑ y∈A, 1/(y:ℝ)) ≤ ∑ j∈J, v j x := by
  have H : ∀ y : ℕ, ∃ j, y∈A → j∈J ∧ S^[j] y=x ∧ ∀ i<j, S^[i] y≠x := by
    intro y
    by_cases h : y∈A
    · obtain ⟨j,q⟩ := (p y h).2
      exact ⟨j,fun _ => q⟩
    exact ⟨0,fun e => False.elim (h e)⟩
  choose f b using H
  rw [mul_sum,←sum_fiberwise_of_maps_to (t:=J) (g:=f) (fun y r => (b y r).1)]
  refine sum_le_sum fun j _ => ?_
  refine le_trans ?_ (Q3FiniteTree.tree x j (A.filter fun z => f z=j) o (by
    intro z u
    obtain ⟨a,e⟩ := mem_filter.mp u
    exact ⟨(p z a).1,e ▸ (b z a).2.1⟩))
  refine sum_le_sum fun z u => ?_
  obtain ⟨a,e⟩ := mem_filter.mp u
  have d := (p z a).1
  rw [←e,mul_one_div]
  exact div_le_div_of_nonneg_right
    (retained (x:=z) (by omega) _ 0 (Q3TreeHit.first (b z a).2.1 (b z a).2.2)
      (fun _ _ => Nat.zero_le _)) (by positivity)

theorem feed {x : ℕ} (o : x%2=1) (A B : ℕ) :
    saved * (∑ z ∈ rows x A B, 1/(z:ℝ)) ≤ 2 * ∑ j ∈ clocks x A B, v j x := by
  have r := selective x ((rows x A B).image oddPart) (clocks x A B) o
    (fun _ m => firstOdd o m)
  have b := mul_le_mul_of_nonneg_left (PeriodSources.oddsOnly (rows x A B)) saved_pos.le
  linarith only [r,b]

#print axioms earlier
#print axioms firstOdd
#print axioms selective
#print axioms feed
end
end Q1BandFeed
