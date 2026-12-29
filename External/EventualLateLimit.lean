import EventualLateLaw
import FloorLadder
import FloorRepeat
import Mathlib.Analysis.Normed.Group.Tannery

/-! The increasing barrier limit counts exactly injective orbits. -/
namespace EventualLateLimit
open scoped Classical
open Finset Filter Topology FloorLaw EventualLate CrossScale Clock24 FloorAtomTail
noncomputable section
variable {N x : ℕ}

def free (x : ℕ) := Function.Injective (run x)

theorem stable (x : ℕ) : free (T x) ↔ free x := (FloorRepeat.injShift x 1).symm

theorem escape (a : free x) (N : ℕ) : late N x := by
  obtain ⟨i,_,q⟩ := FloorLadder.last a (le_max_left x N)
  refine ⟨i+1,?_⟩
  unfold minimum
  rw [←shifted]
  apply (le_max_right x N).trans
  exact (q _ (by omega)).le

theorem trapped (a : ¬free x) : ∀ᶠ N in atTop, ¬late N x := by
  unfold free Function.Injective at a
  push Not at a
  obtain ⟨i,j,t,r⟩ := a
  obtain ⟨i,j,e,l⟩ : ∃ i j, run x i=run x j ∧ i<j := by
    rcases lt_or_gt_of_ne r with h|h
    · exact ⟨i,j,t,h⟩
    exact ⟨j,i,t.symm,h⟩
  have rep (k : ℕ) : run x (i+(j-i)*k) = run x i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,shifted,ih,←shifted,Nat.add_sub_of_le l.le,e]
  filter_upwards [eventually_gt_atTop (run x i)] with N p
  rintro ⟨k,h⟩
  have u : k ≤ i+(j-i)*k :=
    le_trans (by simpa using Nat.mul_le_mul_right k (show 1 ≤ j-i by omega)) (Nat.le_add_left ..)
  have q : N ≤ run x (i+(j-i)*k) := (h.trans (mono x u)).trans (min_le _ 0)
  rw [rep] at q
  exact p.not_ge q

theorem point (x : ℕ) : ∀ᶠ N in atTop, late N x ↔ free x := by
  by_cases h : free x
  · exact Eventually.of_forall fun N => iff_of_true (escape h N) h
  filter_upwards [trapped h] with N p
  exact iff_of_false p h

theorem limit : Tendsto (fun N => density (late N)) atTop (𝓝 (density free)) := by
  have d : Tendsto (fun N => NetSum.net (late N)) atTop (𝓝 (NetSum.net free)) := by
    apply tendsto_tsum_of_dominated_convergence (f:=fun N => NetSum.part (late N))
      (g:=NetSum.part free) NetSum.absolute
    · intro x
      apply tendsto_const_nhds.congr'
      filter_upwards [point x] with N p
      simp only [NetSum.part,p]
    filter_upwards with N x
    rw [Real.norm_eq_abs]
    unfold NetSum.part
    split
    · exact le_rfl
    simp
  exact (d.const_mul 2).div_const ScaleLog.D

theorem lower (N : ℕ) : density free ≤ density (late N) := by
  apply le_of_tendsto_of_tendsto (law stable) (law (EventualLate.stable N))
  filter_upwards with h
  unfold freq
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  exact card_le_card fun x hx =>
    mem_filter.mpr ⟨(mem_filter.mp hx).1, escape (mem_filter.mp hx).2 N⟩

theorem uniform (a : ∃ x, 0<x ∧ free x) :
    ∃ δ : ℝ, 0<δ ∧ ∀ N, δ ≤ density (late N) :=
  ⟨density free, lower_bound stable a, lower⟩

theorem criterion :
    (∀ ε : ℝ, 0 < ε → ∃ N, density (late N) < ε) ↔
      ∀ x : ℕ, 0<x → ¬Function.Injective (run x) := by
  constructor
  · intro e x p a
    obtain ⟨δ,r,g⟩ := uniform ⟨x,p,a⟩
    obtain ⟨N,t⟩ := e δ r
    exact t.not_ge (g N)
  intro h ε p
  have n (x : ℕ) : ¬free x := by
    by_cases o : x=0
    · subst x
      exact fun a => Nat.zero_ne_one (a (show run 0 0 = run 0 1 by decide))
    exact h _ (by omega)
  have e : density free = 0 := by simp [density,NetSum.net,NetSum.part,n]
  exact (limit.eventually (gt_mem_nhds (e.trans_lt p))).exists

theorem finiteCriterion {t : ℕ → ℕ} (v : ∀ h, 5*(h+1) ≤ t h) :
    (∀ ε : ℝ, 0 < ε → ∃ N, ∀ᶠ h in atTop, EventualLateLaw.finiteRate N t h < ε) ↔
      ∀ x : ℕ, 0<x → ¬Function.Injective (run x) := by
  rw [←criterion]
  constructor
  · intro a ε e
    obtain ⟨N,q⟩ := a (ε/2) (half_pos e)
    refine ⟨N,lt_of_le_of_lt ?_ (half_lt_self e)⟩
    exact le_of_tendsto (EventualLateLaw.window N v) (q.mono fun _ b => b.le)
  intro a ε e
  obtain ⟨N,q⟩ := a ε e
  exact ⟨N,(EventualLateLaw.window N v).eventually (gt_mem_nhds q)⟩

#print axioms limit
#print axioms uniform
#print axioms criterion
#print axioms finiteCriterion
end
end EventualLateLimit
