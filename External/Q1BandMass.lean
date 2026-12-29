-- Lean 4.30.0-rc2. Import Q1_BandFeed, or Q1BandFeed after integration.
import Q1BandFeed
namespace Q1BandMass
open Finset Classical Filter CrossScale Q1BandFeed PeriodMoment PeriodPropagation
open Q2ReadyMass TimedPrefix MinOrdinary FloorRoot
noncomputable section

def usable (x z : ℕ) := ready z ∧ Hits x z

theorem difference (x A B : ℕ) :
    credit (usable x) B ≤ credit (usable x) A + 1 + ∑ z ∈ rows x A B, 1/(z:ℝ) := by
  let PA := sources x (2^A)
  let PB := sources x (2^B)
  have s : PB ⊆ PA ∪ rows x A B := by
    intro z u
    by_cases w : 2^A ≤ z
    · exact mem_union_right _ (mem_filter.mpr ⟨u,w⟩)
    obtain ⟨q,p⟩ := memInitial.mp u
    exact mem_union_left _ (memInitial.mpr ⟨mem_Ico.mpr
      ⟨(mem_Ico.mp q).1,lt_of_not_ge w⟩,p⟩)
  have e : Disjoint PA (rows x A B) := by
    refine disjoint_left.mpr fun z u m => ?_
    exact (mem_filter.mp m).2.not_gt (mem_Ico.mp (memInitial.mp u).1).2
  have d : (PA.card:ℝ) ≤ 2^A := by
    have l : PA ⊆ range (2^A) := fun _ u => mem_range.mpr (mem_Ico.mp (memInitial.mp u).1).2
    exact_mod_cast (card_le_card l).trans (card_range _).le
  calc
    _ ≤ ∑ z ∈ PB, 1/(z:ℝ) := sum_le_sum fun _ _ => sub_le_self _ (by positivity)
    _ ≤ ∑ z ∈ PA ∪ rows x A B, 1/(z:ℝ) :=
      sum_le_sum_of_subset_of_nonneg s (by intros;positivity)
    _ ≤ _ := by
      rw [sum_union e]
      apply add_le_add_left
      change (∑ z ∈ PA, 1/(z:ℝ)) ≤ (∑ z ∈ PA, (1/(z:ℝ) - 1/(2:ℝ)^A)) + 1
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one_div]
      linarith only [(div_le_one (by positivity : 0 < (2:ℝ)^A)).mpr d]

theorem block {x : ℕ} {r : ℝ} {L : ℕ}
    (p : ∀ N≥L, r*(N:ℝ) ≤ ((sources x N).card:ℝ)) {A B : ℕ} (a : L≤A) (b : A≤B) :
    r/2*((B:ℝ)-A) ≤ 1 + ∑ z∈rows x A B, 1/(z:ℝ) := by
  have f : credit (usable x) A + r/2*((B:ℝ)-A) ≤ credit (usable x) B := by
    induction B,b using Nat.le_induction with
    | base => simp
    | succ h l ih =>
      have w := p (2^h) ((a.trans l).trans Nat.lt_two_pow_self.le)
      push_cast at w
      have v : r/2 ≤ ((initial (usable x) (2^h)).card:ℝ) / (2:ℝ)^(h+1) := by
        change r/2 ≤ ((sources x (2^h)).card:ℝ) / (2:ℝ)^(h+1)
        rw [le_div_iff₀ (by positivity),pow_succ]
        linarith only [w]
      push_cast
      linarith only [ih,v,Q2ReadyMass.step (usable x) h]
  linarith only [f,difference x A B]

theorem lower {x : ℕ} (o : x%2=1) (u : x%3≠0) :
    ∃ c : ℝ, 0<c ∧ ∃ L W : ℕ, ∀ A B : ℕ, L≤A → A+W≤B →
      c*((B:ℝ)-A) ≤ ∑ j∈clocks x A B, v j x := by
  obtain ⟨r,p,b⟩ := Q2ReadyMass.count o u
  obtain ⟨L,h⟩ := eventually_atTop.1 b
  obtain ⟨W,w⟩ := exists_nat_gt (4/r)
  have d := saved_pos
  refine ⟨saved*(r/8),by positivity,L,W,?_⟩
  intro A B a l
  have g := block h a (show A≤B by omega)
  have q : (W:ℝ) ≤ (B:ℝ)-A := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show W+A≤B by omega)
  have e := (div_lt_iff₀ p).mp (w.trans_le q)
  have t : r/4*((B:ℝ)-A) ≤ ∑ z ∈ rows x A B, 1/(z:ℝ) := by linarith only [e,g]
  linarith only [mul_le_mul_of_nonneg_left t d.le,feed o A B]

#print axioms difference
#print axioms block
#print axioms lower
end
end Q1BandMass
