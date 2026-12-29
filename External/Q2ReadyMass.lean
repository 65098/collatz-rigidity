-- Lean 4.30.0-rc2. All positive starts, with no parity restriction on z.
import MinDensity
import FloorRootDensity
namespace Q2ReadyMass
open Finset Classical Filter TimedPrefix MinOrdinary FloorRoot CollatzPredecessorDensity
noncomputable section

def sources (x N : ℕ) := initial (fun z => ready z ∧ Hits x z) N
theorem memInitial {P : ℕ → Prop} {N z : ℕ} : z ∈ initial P N ↔ z ∈ Ico 1 N ∧ P z := mem_filter


theorem count {x : ℕ} (o : x%2=1) (u : x%3≠0) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ N in atTop, r*N ≤ ((sources x N).card:ℝ) := by
  obtain ⟨r,p,L,g⟩ := predecessors_positive_lower_density (a:=x) (by omega)
    (fun d => u (Nat.mod_eq_zero_of_dvd d))
  refine ⟨r/2,by positivity,?_⟩
  have f := MinDensity.joint
  unfold sparse at f
  filter_upwards [f.eventually (gt_mem_nhds (show (0:ℝ) < r/2 by positivity)),
    eventually_gt_atTop L] with N b h
  have m := g N (by omega)
  unfold countBelow Erdos1135.Terras.natCount at m
  rw [Nat.count_eq_card_filter_range] at m
  let E := initial (fun z => ¬ready z) N
  have s : ((range N).filter fun z => z ∈ predecessors x) ⊆ sources x N ∪ E := by
    intro z a
    obtain ⟨v,k⟩ := mem_filter.mp a
    change 0<z ∧ Reaches z x at k
    have t := mem_Ico.mpr (show 1≤z ∧ z<N from ⟨k.1,mem_range.mp v⟩)
    by_cases e : ready z
    · exact mem_union_left _ (memInitial.mpr ⟨t,e,(FloorRootDensity.shortcut x z o).mp k.2⟩)
    exact mem_union_right _ (memInitial.mpr ⟨t,e⟩)
  have j := (card_le_card s).trans (card_union_le ..)
  have v := m.trans (Nat.cast_le.mpr j)
  rw [Nat.cast_add] at v
  change (E.card:ℝ)/N < r/2 at b
  have t : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  rw [div_lt_iff₀ t] at b
  linarith only [v,b]

def credit (P : ℕ → Prop) (h : ℕ) : ℝ :=
  ∑ z ∈ initial P (2^h), (1/(z:ℝ) - 1/(2:ℝ)^h)

theorem step (P : ℕ → Prop) (h : ℕ) :
    credit P h + ((initial P (2^h)).card:ℝ) / (2:ℝ)^(h+1) ≤ credit P (h+1) := by
  have s : initial P (2^h) ⊆ initial P (2^(h+1)) := by
    intro z a
    obtain ⟨v,k⟩ := mem_filter.mp a
    obtain ⟨p,q⟩ := mem_Ico.mp v
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨p,q.trans_le (Nat.pow_le_pow_right (by decide) (by omega))⟩,k⟩
  unfold credit
  calc
    _ = ∑ z ∈ initial P (2^h), (1/(z:ℝ) - 1/(2:ℝ)^(h+1)) := by
      rw [sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,pow_succ]
      ring
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg s
      intro z a _
      obtain ⟨p,q⟩ := mem_Ico.mp (mem_filter.mp a).1
      apply sub_nonneg.mpr
      exact one_div_le_one_div_of_le (by exact_mod_cast (show 0<z from p))
        (by exact_mod_cast q.le)

theorem harmonic (P : ℕ → Prop) {r : ℝ} (p : 0<r)
    (b : ∀ᶠ N in atTop, r*N ≤ ((initial P N).card:ℝ)) :
    ∀ᶠ h : ℕ in atTop, r/4*h ≤ ∑ z ∈ initial P (2^h), 1/(z:ℝ) := by
  obtain ⟨L,g⟩ := eventually_atTop.1 b
  have f (h : ℕ) (a : L≤h) : r/2*((h:ℝ)-L) ≤ credit P h := by
    induction h,a using Nat.le_induction with
    | base =>
      rw [sub_self,mul_zero]
      apply sum_nonneg
      intro z e
      obtain ⟨k,j⟩ := mem_Ico.mp (mem_filter.mp e).1
      exact sub_nonneg.mpr (one_div_le_one_div_of_le
        (by exact_mod_cast (show 0<z from k)) (by exact_mod_cast j.le))
    | succ h a ih =>
      have w := g (2^h) (a.trans (Nat.lt_two_pow_self.le))
      push_cast at w
      have v : r/2 ≤ ((initial P (2^h)).card:ℝ) / (2:ℝ)^(h+1) := by
        rw [le_div_iff₀ (by positivity),pow_succ]
        linarith only [w]
      push_cast
      linarith only [ih,v,step P h]
  filter_upwards [eventually_ge_atTop (2*L)] with h a
  have k : 2*(L:ℝ) ≤ h := by exact_mod_cast a
  apply le_trans _ (show credit P h ≤ ∑ z ∈ initial P (2^h), 1/(z:ℝ) from
    sum_le_sum fun _ _ => sub_le_self _ (by positivity))
  exact le_trans (by nlinarith only [mul_le_mul_of_nonneg_left k p.le]) (f h (by omega))

theorem lower {x : ℕ} (o : x%2=1) (u : x%3≠0) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ h : ℕ in atTop,
      c*h ≤ ∑ z ∈ sources x (2^h), 1/(z:ℝ) := by
  obtain ⟨r,p,b⟩ := count o u
  exact ⟨r/4,by positivity,harmonic (fun z => ready z ∧ Hits x z) p b⟩

#print axioms count
#print axioms harmonic
#print axioms lower
end
end Q2ReadyMass
