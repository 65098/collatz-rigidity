import PeriodEscape

/-! A sufficient finite-window condition for absence of infinite injective
orbits. The independent condition on periodic points is left explicit. -/
namespace PeriodScan
open Finset CrossScale Clock24 PeriodEscape PeriodMoment PeriodWindow GateTest
noncomputable section

def alarms (N H : ℕ) (e : ℝ) :=
  (good N).filter fun n => ∃ y ∈ period n, 2^H ≤ y ∧
    (∀ k ∈ (Icc 1 n : Finset ℕ), run y k ≠ y) ∧ e ≤ v n y

def quiet : Prop :=
  ∀ e : ℝ, 0<e → ∀ L : ℕ, ∃ N ≥ L, ∃ H : ℕ,
    2*(alarms N H e).card + 64*2^Q3ShellCount.cut H < N+1

def cycles : Prop :=
  ∀ x : ℕ, 0<x → ∀ d : ℕ, 0<d → run x d = x → Converges x

theorem forced {x : ℕ} (p : 0<x) (a : x%2=1) (h : Function.Injective (run x))
    {N : ℕ} (l : x≤N) (H : ℕ) :
    N+1 ≤ 2*(alarms N H (PeriodPropagation.saved / x)).card + 64*2^Q3ShellCount.cut H := by
  have u : active x N H ⊆ alarms N H (PeriodPropagation.saved / x) := by
    intro n m
    obtain ⟨y,b,c,i,z⟩ := witness p a h l m
    refine mem_filter.mpr ⟨(mem_filter.mp m).1,y,b,c,?_,z⟩
    intro k e f
    have w := i (show run y k = run y 0 from f)
    have := (mem_Icc.mp e).1
    omega
  exact (PeriodEscape.many p h N H).trans (by have := card_le_card u; omega)

theorem repeats (q : quiet) {x : ℕ} (p : 0<x) : ¬ Function.Injective (run x) := by
  intro h
  obtain ⟨r,a,i,b⟩ := Q1Retention.description x p
  have u : Function.Injective (run (Q1Retention.oddPart x)) := by
    intro j k e
    rw [← b,← shifted,← shifted] at e
    exact Nat.add_left_cancel (h e)
  obtain ⟨N,l,H,w⟩ := q _ (div_pos PeriodPropagation.saved_pos
    (show (0:ℝ)<Q1Retention.oddPart x by exact_mod_cast r)) (Q1Retention.oddPart x)
  exact (forced r a u l H).not_gt w

theorem sufficient (q : quiet) (c : cycles) : ∀ x, 0<x → Converges x := by
  intro x p
  have f (i j : ℕ) (l : i<j) (e : run x i=run x j) : Converges x := by
    have a : run (run x i) (j-i)=run x i := by
      rw [←shifted,Nat.add_sub_of_le l.le,e]
    obtain ⟨t,b⟩ := c _ (GateTest.pos x i p) (j-i) (by omega) a
    exact ⟨i+t,by rw [shifted,b]⟩
  by_contra k
  apply repeats q p
  intro i j e
  rcases lt_trichotomy i j with l|l|l
  · exact (k (f i j l e)).elim
  · exact l
  · exact (k (f j i l e.symm)).elim

#print axioms forced
#print axioms repeats
#print axioms sufficient
end
end PeriodScan
