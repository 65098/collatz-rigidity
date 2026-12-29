import PeriodSources
import PeriodScan

/-! A fixed-unit Cesaro lower bound from positive predecessor density.
No uniform Syracuse atom floor is assumed. -/
namespace PeriodMean
open Finset Filter CrossScale Clock24 PeriodMoment PeriodPropagation Q1Retention
noncomputable section

theorem linear {x : ℕ} (o : x%2=1) (u : x%3≠0) :
    ∃ b : ℝ, 0<b ∧ ∀ᶠ n : ℕ in atTop, b*n ≤ ∑ i ∈ range n, v i x := by
  obtain ⟨r,p,a⟩ := Q2ReadyMass.lower o u
  obtain ⟨H,j⟩ := eventually_atTop.mp a
  have q := saved_pos
  refine ⟨saved*r/10, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (4*H+4*Q1HitClock.lag x+20)] with n l
  have f := PeriodSources.feed (h:=n/4) (n:=n) o (by omega)
  have d := (mul_le_mul_of_nonneg_left (j (n/4) (by omega)) q.le).trans f
  have k : (n:ℝ) ≤ 5 * ((n/4 : ℕ):ℝ) := by exact_mod_cast (show n ≤ 5*(n/4) by omega)
  linarith only [d,mul_le_mul_of_nonneg_left k (mul_pos q p).le]

theorem obstruction {x : ℕ} (o : x%2=1) (u : x%3≠0) (h : Function.Injective (run x)) :
    ∃ e : ℝ, 0<e ∧ ∀ᶠ n : ℕ in atTop, ¬ PeriodTail.small n e := by
  obtain ⟨r,p,b⟩ := linear o u
  refine ⟨saved*r,mul_pos saved_pos p,?_⟩
  filter_upwards [b,eventually_ge_atTop x] with n a l
  exact fun s => a.not_gt (necessary (by omega) o h l s)

theorem shift {x : ℕ} (h : Function.Injective (run x)) (t : ℕ) :
    Function.Injective (run (run x t)) := by
  intro i j e
  rw [←shifted,←shifted] at e
  exact Nat.add_left_cancel (h e)

theorem unit {x : ℕ} (p : 0<x) (h : Function.Injective (run x)) :
    ∃ y : ℕ, y%2=1 ∧ y%3≠0 ∧ Function.Injective (run y) := by
  obtain ⟨r,a,t,b⟩ := description x p
  let z := T (oddPart x)
  have k : run x (t+1)=z := by rw [run,b]
  have f : z%3≠0 := by unfold z T; split <;> omega
  obtain ⟨_,d,i,e⟩ := description z (tpos _ r)
  refine ⟨oddPart z,d,?_,?_⟩
  · rw [←e]
    exact GateTest.unit _ _ f
  · rw [←e,←k]
    exact shift (shift h _) _

def sparse : Prop := ∀ e : ℝ, 0<e → ∃ᶠ n : ℕ in atTop, PeriodTail.small n e

theorem repeats (s : sparse) {x : ℕ} (p : 0<x) : ¬ Function.Injective (run x) := by
  intro h
  obtain ⟨y,a,u,i⟩ := unit p h
  obtain ⟨e,b,f⟩ := obstruction a u i
  exact s e b f

theorem sufficient (s : sparse) (c : PeriodScan.cycles) : ∀ x, 0<x → GateTest.Converges x := by
  intro x p
  have b := repeats s p
  unfold Function.Injective at b
  push Not at b
  obtain ⟨i,j,a,d⟩ := b
  have f (i j : ℕ) (l : i<j) (e : run x i=run x j) : GateTest.Converges x := by
    have r : run (run x i) (j-i)=run x i := by
      rw [←shifted,Nat.add_sub_of_le l.le,e]
    obtain ⟨t,w⟩ := c _ (GateTest.pos x i p) (j-i) (by omega) r
    exact ⟨i+t,by rw [shifted,w]⟩
  rcases lt_or_gt_of_ne d with l|l
  · exact f i j l a
  · exact f j i l a.symm

#print axioms linear
#print axioms obstruction
#print axioms repeats
#print axioms sufficient
end
end PeriodMean
