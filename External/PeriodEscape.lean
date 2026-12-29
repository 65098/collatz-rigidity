import PeriodPropagation
import PeriodWindow
import Q3ShellPrefix

/-! A moving witness on many good clocks, using only real forward iterates. -/
namespace PeriodEscape
open CrossScale Clock24 Finset PeriodMoment PeriodWindow PeriodSpine Q1Retention
noncomputable section

theorem shiftedInj {x : ℕ} (p : 0<x) (h : Function.Injective (run x)) (r : ℕ) :
    Function.Injective (fun i => run (S^[i] x) r) := by
  intro i j e
  obtain ⟨u,_,a⟩ := reach x p i
  obtain ⟨w,_,b⟩ := reach x p j
  change run (S^[i] x) r = run (S^[j] x) r at e
  rw [← a,← b,← shifted,← shifted] at e
  have t := Nat.add_right_cancel (h e)
  apply inj p h
  change S^[i] x = S^[j] x
  rw [← a,← b,t]

theorem few {x : ℕ} (p : 0<x) (h : Function.Injective (run x)) (A : Finset ℕ) (H : ℕ) :
    (A.filter fun i => S^[i] x < 2^H).card ≤ 32*2^Q3ShellCount.cut H := by
  apply Q3ShellPrefix.aggregate (x:=fun i => S^[i] x)
  · exact fun i b => ⟨orbitPos x p i,(mem_filter.mp b).2⟩
  intro r _ i _ _ j _ _ l e
  exact False.elim (l.ne (shiftedInj p h r e))

def active (x N H : ℕ) := (good N).filter fun i => 2^H ≤ S^[i] x

theorem many {x : ℕ} (p : 0<x) (h : Function.Injective (run x)) (N H : ℕ) :
    N+1 ≤ 2*(active x N H).card + 64*2^Q3ShellCount.cut H := by
  have u := card_filter_add_card_filter_not (s:=good N) (fun i => S^[i] x < 2^H)
  simp only [not_lt] at u
  unfold active
  have b := PeriodWindow.many N
  have c := few p h (good N) H
  omega

theorem witness {x : ℕ} (p : 0<x) (a : x%2=1) (h : Function.Injective (run x))
    {N H n : ℕ} (l : x≤N) (m : n ∈ active x N H) :
    ∃ y ∈ period n, 2^H ≤ y ∧ Function.Injective (run y) ∧
      PeriodPropagation.saved / x ≤ v n y := by
  obtain ⟨g,b⟩ := mem_filter.mp m
  have u := (mem_Icc.mp (mem_filter.mp g).1).1
  refine ⟨S^[n] x,inside p a (l.trans u),b,?_,?_⟩
  · obtain ⟨j,_,e⟩ := reach x p n
    intro r s z
    rw [← e,← shifted,← shifted] at z
    exact Nat.add_left_cancel (h z)
  · simpa only [PeriodPropagation.saved,neg_div] using floorMass p a h n

#print axioms shiftedInj
#print axioms few
#print axioms many
#print axioms witness
end
end PeriodEscape
