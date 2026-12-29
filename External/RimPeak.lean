import RimClass
namespace RimPeak
open Finset Classical CrossScale NetBad NetGraph ScaleAtom ScaleJoin ScaleGoal
open RimAnchor RimLaw RimMatch RimClass Filter Topology
noncomputable section
variable {ε : ℝ}

def ratio (M : ℕ) := (maxJoins M:ℝ)/(2*M:ℕ)

theorem ceiling (p : 0<ε) :
    ∀ᶠ N in atTop, ∀ A, atom N A → share N A < largest*κ + ε := by
  obtain ⟨H,r⟩ := remote p
  have g : ∀ᶠ N in atTop, ∀ x ∈ Finset.range H, ∀ B, atom N B → x ∈ B →
      |share N B-weight x*κ| < ε := by
    rw [eventually_all_finset]
    exact fun x _ => pinned x p
  filter_upwards [g,r,badAnchors H] with N a b c
  intro A u
  by_cases h : ∀ x ∈ A, H≤x
  · exact (b A u h).trans_le (le_add_of_nonneg_left (mul_nonneg RimClass.range.1 constant))
  push Not at h
  obtain ⟨x,v,l⟩ := h
  have f := (abs_lt.mp (a x (mem_range.mpr l) A u v)).2
  have w : weight x ≤ largest := by
    simpa only [label,if_pos (c A u.1 x v l)] using bounded x
  linarith only [f,mul_le_mul_of_nonneg_right w constant]

theorem upper (p : 0<ε) :
    ∀ᶠ M in atTop, ratio M < largest*κ+ε := by
  filter_upwards [(ScaleStable.grow (by decide : 0<2)).eventually (ceiling p)] with M f
  by_cases h : (atoms (2*M)).Nonempty
  · obtain ⟨A,a,b⟩ := exists_mem_eq_sup _ h (fun A => (joins A).card)
    rw [ratio,maxJoins,b]
    exact f A (mem_filter.mp a).2
  have g : maxJoins M = 0 := by rw [maxJoins,not_nonempty_iff_eq_empty.mp h,sup_empty];rfl
  rw [ratio,g,Nat.cast_zero,zero_div]
  exact add_pos_of_nonneg_of_pos (mul_nonneg RimClass.range.1 constant) p

theorem lower (p : 0<ε) :
    ∀ᶠ M in atTop, largest*κ-ε < ratio M := by
  by_cases h : ∃ x, E x
  · obtain ⟨a,b,c⟩ := attained h
    have w := ScaleStable.grow (by decide : 0<2)
    filter_upwards [w.eventually (pinned a p),w.eventually (eventually_gt_atTop a)] with M f g
    obtain ⟨B,u,v⟩ := witness b g
    have e := (abs_lt.mp (f B u v)).1
    have l : (joins B).card ≤ maxJoins M := le_sup (f:=fun A => (joins A).card)
      (mem_filter.mpr ⟨member.mpr u.1,u⟩)
    have k : share (2*M) B ≤ ratio M :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr l) (by positivity)
    rw [c] at e
    linarith only [e,k]
  have z : largest = 0 := by
    apply le_antisymm _ RimClass.range.1
    apply ciSup_le
    intro x
    rw [label,if_neg (fun t => h ⟨x,t⟩)]
  rw [z,zero_mul,zero_sub]
  exact Eventually.of_forall fun M => lt_of_lt_of_le (neg_lt_zero.mpr p)
    (by unfold ratio;positivity)

theorem limit : Tendsto (fun M : ℕ => (maxJoins M:ℝ)/M) atTop (𝓝 (2*largest*κ)) := by
  have u : Tendsto ratio atTop (𝓝 (largest*κ)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε p
    filter_upwards [upper p,lower p] with M v w
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith
  rw [mul_assoc]
  apply (u.const_mul 2).congr'
  filter_upwards with M
  unfold ratio
  push_cast
  ring
#print axioms limit
end
end RimPeak
