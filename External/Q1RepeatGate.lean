-- Lean 4.30.0-rc2. Depends only on Q1_Retention and its imports.
import Q1Retention

/-! Last exits can discard every first-occurrence toll at once.
Only repeated visits beyond the cut retain their true tolls. -/
namespace Q1RepeatGate
open Finset CrossScale Q1FinalVisit Q1Retention PeriodMoment PeriodCap
noncomputable section

def Wide (G : Finset ℕ) (k : ℕ) : Prop :=
  ∀ y : ℕ, y%2=1 → y < 2^(k+1) → y ∈ G

def fresh (x i : ℕ) : Prop := ∀ j ∈ range i, S^[j] x ≠ S^[i] x
open Classical in
def renew (x t : ℕ) := ∏ i ∈ (range t).filter (fresh x), w (S^[i] x)
open Classical in
def redo (x t : ℕ) := ∏ i ∈ (range t).filter (fun i => ¬fresh x i), w (S^[i] x)

def save (k : ℕ) := Real.exp (-Q1SparseRun.cost k/3)

theorem factor (x t : ℕ) : weight x t = renew x t * redo x t := by
  classical
  exact (prod_filter_mul_prod_filter_not (range t) (fresh x) (fun i => w (S^[i] x))).symm

theorem strip (x : ℕ) : oddPart x ≤ x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [oddPart]
    split
    · exact (ih (x/2) (by omega)).trans (by omega)
    · exact le_rfl

theorem high {G : Finset ℕ} {k x t : ℕ} (a : Wide G k) (p : 0<x)
    (h : avoids G x t) {i : ℕ} (l : i<t) : k ≤ (S^[i] x).log2 := by
  have e : 2^(k+1) ≤ S^[i+1] x := by
    apply le_of_not_gt
    intro b
    apply h (i+1) (by omega) l
    refine a _ ?_ b
    rw [Function.iterate_succ_apply']
    exact (description _ (tpos _ (orbitPos x p i))).2.1
  rw [Function.iterate_succ_apply',pow_succ'] at e
  have u : S (S^[i] x) ≤ 2*S^[i] x := by
    apply (strip _).trans
    unfold T
    split <;> omega
  exact (Nat.le_log2 (orbitPos x p i).ne').mpr (by omega)

theorem renew_bounds {G : Finset ℕ} {k x t : ℕ} (a : Wide G k) (p : 0<x)
    (h : avoids G x t) : save k ≤ renew x t ∧ renew x t ≤ 1 := by
  classical
  let A := (range t).filter (fresh x)
  have injA : Set.InjOn (fun i => S^[i] x) (↑A : Set ℕ) := by
    intro i b j c e
    have bi := (mem_filter.mp b).2
    have cj := (mem_filter.mp c).2
    exact le_antisymm (le_of_not_gt fun l => bi j (mem_range.mpr l) e.symm)
      (le_of_not_gt fun l => cj i (mem_range.mpr l) e)
  have b := Q1SparseRun.finite (x:=x) k (A.image fun i => S^[i] x) (by
    intro y m
    obtain ⟨i,f,rfl⟩ := mem_image.mp m
    obtain ⟨d,_,e⟩ := reach x p i
    exact ⟨orbitPos x p i,⟨d,e⟩,high a p h (mem_range.mp (mem_filter.mp f).1)⟩)
  rw [sum_image injA] at b
  constructor
  · apply le_trans _ (prod_le_prod (s:=A)
      (f:=fun i => Real.exp (-((1:ℝ)/S^[i] x)/3)) (g:=fun i => w (S^[i] x))
      (fun i _ => (Real.exp_pos _).le) (fun i _ => low_one _ (orbitPos x p i)))
    rw [←Real.exp_sum,←sum_div,sum_neg_distrib]
    exact Real.exp_le_exp.mpr (by linarith)
  · exact prod_le_one (fun i _ => (Real.exp_pos _).le.trans (low_one _ (orbitPos x p i)))
      (fun i _ => by unfold w; exact sub_le_self _ (by positivity))

theorem redo_nonneg {x : ℕ} (p : 0<x) (t : ℕ) : 0 ≤ redo x t :=
  prod_nonneg fun i _ => (Real.exp_pos _).le.trans (low_one _ (orbitPos x p i))

theorem clean {x t : ℕ} (u : Set.InjOn (fun i => S^[i] x) (↑(range t) : Set ℕ)) :
    redo x t = 1 := by
  classical
  have e : (range t).filter (fun i => ¬fresh x i) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i m
    obtain ⟨b,c⟩ := mem_filter.mp m
    apply c
    intro j l z
    have d := mem_range.mp l
    exact d.ne (u (mem_range.mpr (lt_trans d (mem_range.mp b))) b z)
  rw [redo,e,prod_empty]

#print axioms factor
#print axioms high
#print axioms renew_bounds
#print axioms clean
end
end Q1RepeatGate
