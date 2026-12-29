import HistoryRecord
import Q3ShellOdd
import PeriodScan

/-!
An odd return repeats the positive energy of its first lap. The boundedness
test below is a separate hypothesis on repeated histories. The ceiling for
nonrepeating histories alone does not give that test.
-/
namespace HistoryCycle
open Finset Filter Clock24 CrossScale Q1Retention HistoryEnergy
noncomputable section

theorem append (x d n : ℕ) :
    energy x (d+n) = energy x d + energy (S^[d] x) n := by
  unfold energy
  rw [sum_range_add]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Nat.add_comm d i, Function.iterate_add_apply]

theorem positive {x d : ℕ} (p : 0 < x) (l : 0 < d) : 0 < energy x d := by
  apply sum_pos
  · intro i _
    have b : (0:ℝ) < S^[i] x := by exact_mod_cast orbitPos x p i
    exact Real.log_pos (lt_add_of_pos_right _ (by positivity))
  exact ⟨0,mem_range.mpr l⟩

theorem laps {x d : ℕ} (r : S^[d] x = x) (k : ℕ) :
    energy x (k*d) = (k:ℝ) * energy x d := by
  induction k with
  | zero => simp [energy]
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm, append, r, ih, Nat.cast_succ]
    ring

theorem grows {x d : ℕ} (p : 0 < x) (l : 0 < d) (r : S^[d] x = x) :
    Tendsto (fun k : ℕ => energy x (k*d)) atTop atTop := by
  apply tendsto_atTop.2
  intro C
  obtain ⟨k,hk⟩ := exists_nat_gt (C / energy x d)
  filter_upwards [eventually_ge_atTop k] with i hi
  rw [laps r]
  exact ((div_lt_iff₀ (positive p l)).mp (hk.trans_le (Nat.cast_le.mpr hi))).le

/-- Excludes the fixed point 1. A bounded subsequence of lap energies
suffices, with no uniformity in the point or return length. -/
def bounded : Prop :=
  ∀ x : ℕ, 0 < x → x%2 = 1 → x ≠ 1 → ∀ d : ℕ, 0 < d → S^[d] x = x →
    ∃ C : ℝ, ∃ᶠ k : ℕ in atTop, energy x (k*d) ≤ C

theorem odd_return (h : bounded) {x d : ℕ} (p : 0 < x) (o : x%2 = 1)
    (l : 0 < d) (r : S^[d] x = x) : x = 1 := by
  by_contra ne
  obtain ⟨C,b⟩ := h x p o ne d l r
  exact b (((grows p l r).eventually (eventually_gt_atTop C)).mono
    (fun _ t => not_le.mpr t))

theorem cycles (h : bounded) : PeriodScan.cycles := by
  intro x p d l r
  obtain ⟨q,o,t,a⟩ := description x p
  let z := oddPart x
  have b : run z d = z := by
    change run (oddPart x) d = oddPart x
    rw [←a,←shifted,Nat.add_comm,shifted,r]
  have e := Q3ShellOdd.project z d
  rw [b,od z o] at e
  have j : 0 < odds z d := by
    obtain ⟨i,u⟩ := Nat.exists_eq_add_of_le l
    rw [u,ChargeLanding.splitOdds]
    have v : odds z 1 = 1 := by simp [odds,run,show z%2=1 from o]
    exact lt_of_lt_of_le (show 0 < odds z 1 by rw [v]; decide) (Nat.le_add_right _ _)
  exact ⟨t,a.trans (odd_return h q o j e.symm)⟩

/-- This interface is exactly the periodic-point condition, not an
unconditional gain over it. -/
theorem equivalence : bounded ↔ PeriodScan.cycles := by
  refine ⟨cycles,?_⟩
  intro c x p o ne d l r
  obtain ⟨t,b,e⟩ := reach x p d
  obtain ⟨i,f⟩ := c x p t (l.trans_le b) (e.trans r)
  have u := Q3ShellOdd.project x i
  rw [f,od 1 (by decide),od x o] at u
  have fixed (k : ℕ) : S^[k] 1 = 1 := by
    have a : S 1 = 1 := by
      change oddPart (2*1) = 1
      rw [ev, od 1 (by decide)]
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',ih,a]
  have ret (k : ℕ) : S^[k*d] x = x := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul,Function.iterate_add_apply,r,ih]
  have hi : odds x i ≤ odds x i * d := Nat.le_mul_of_pos_right _ l
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hi
  have eq := ret (odds x i)
  rw [hk,Nat.add_comm,Function.iterate_add_apply,←u,fixed] at eq
  exact (ne eq.symm).elim

#print axioms equivalence
#print axioms append
#print axioms positive
#print axioms laps
#print axioms grows
#print axioms odd_return
#print axioms cycles
end
end HistoryCycle
