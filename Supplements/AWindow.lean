import EventualLateLaw
import FloorClock
import ForestGateFamily
import ForestAverage
import GuardImpostor
namespace AuditWindow
open scoped Classical
open Finset GateTest CrossScale Clock24 FloorClock Q3ShellCount Filter

theorem point {x t h : ℕ} (p : 0 < x) (q : 0 < h) :
    (∀ i ≤ h, 2 ≤ run x (t+i)) ↔ 1 ∉ (range (t+h+1)).image (run x) := by
  constructor
  · intro a hit
    obtain ⟨j,m,e⟩ := mem_image.mp hit
    have l := mem_range.mp m
    by_cases y : j ≤ t
    · have f : run x t = 1 ∨ run x t = 2 := by
        rw [← Nat.add_sub_of_le y,shifted,e]
        exact GuardImpostor.pair _
      have b := a 0 (Nat.zero_le _)
      rw [Nat.add_zero] at b
      have c := a 1 q
      rw [run,show run x t=2 by omega] at c
      exact (by decide : ¬2 ≤ T 2) c
    · have b := a (j-t) (by omega)
      rw [Nat.add_sub_of_le (by omega),e] at b
      omega
  · intro a i m
    have b := GateTest.pos x (t+i) p
    have c : run x (t+i) ≠ 1 := fun e => a (mem_image.mpr ⟨_,mem_range.mpr (by omega),e⟩)
    omega

theorem exactRate (t : ℕ → ℕ) {h : ℕ} (q : 0 < h) :
    EventualLateLaw.finiteRate 2 t h = ((misses h (t h+h)).card:ℝ)/2^h := by
  classical
  unfold EventualLateLaw.finiteRate FloorLaw.freq misses
  apply congrArg (fun s : Finset ℕ => (s.card:ℝ)/2^h)
  ext x
  simp only [mem_filter]
  exact and_congr_right fun hx => point ((Nat.two_pow_pos h).trans_le (mem_Ico.mp hx).1) q

theorem zeroCase : 2 ≤ run 1 5 ∧ 1 ∈ (range (5+0+1)).image (run 1) := by decide

theorem realBoundary {Z : ForestGateFamily.Book} {n : ℕ}
    (f : ForestGateFamily.family Z n) : ∃ x, 0 < x ∧ ¬Converges x := by
  obtain ⟨y,U,a,b,_⟩ := f
  obtain ⟨j,h⟩ := card_pos.mp (Nat.zero_lt_of_lt a)
  have g := (b j h).2.2.1
  exact ⟨_,Nat.succ_pos _,(mem_filter.mp (ForestGateFamily.edgeSub Z j g)).2.2.2⟩

theorem familyIff {Z : ForestGateFamily.Book} (s : ForestGateTrim.Small Z) :
    (∃ n, ForestGateFamily.family Z n) ↔ ∃ x, 0 < x ∧ ¬Converges x := by
  exact ⟨fun ⟨_,f⟩ => realBoundary f,fun b => (ForestGateFamily.forced s b).exists⟩

theorem averageIff (K : ℕ → ℕ → ℕ → ℕ) (A : ℕ) :
    (∃ R : ℝ, ∃ᶠ H in atTop, ForestScoreCost.cost (ForestFast.fast K) A H ≤ R) ↔
    ∀ x, 0<x → Converges x := by
  constructor
  · rintro ⟨R,h⟩
    exact CollatzGoal.criterion.mpr (ForestAverage.sufficient K A h)
  intro g
  have z (i : ℕ) : ForestFast.fast K i = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x m
    have d := ForestFirst.sub K i m
    have u := (mem_filter.mp (mem_filter.mp (mem_filter.mp d).1).1).2
    exact u.1.1.2.2 (g _ (Nat.succ_pos _))
  refine ⟨0,Frequently.of_forall fun H => ?_⟩
  simp [ForestScoreCost.cost,GuardSourceTower.low,z]
#print axioms point
#print axioms exactRate
#print axioms zeroCase
#print axioms realBoundary
#print axioms familyIff
#print axioms averageIff
end AuditWindow
