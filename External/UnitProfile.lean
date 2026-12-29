import UnitEntryPeak

/-! Diagonal profile indexed by all integer time shifts. The source at a
negative clock is zero, and clock zero is included at the moving boundary. -/
namespace UnitProfile
open Finset PeriodMoment PeriodPropagation Q1Retention CrossScale UnitEntry UnitEntryPeak
noncomputable section
variable {x : ℕ}

def row (x i : ℕ) (a : ℤ) : ℝ :=
  if 0 ≤ (i:ℤ)+a then v ((i:ℤ)+a).toNat (S^[i] x) else 0

def source (x i : ℕ) (a : ℤ) : ℝ :=
  if 0 ≤ (i:ℤ)+a then f x i ((i:ℤ)+a).toNat / weight x i else 0

def bound (x i : ℕ) := major x i / saved

theorem control (o : x%2=1) (h : Function.Injective (run x)) (i : ℕ) (a : ℤ) :
    0 ≤ source x i a ∧ source x i a ≤ bound x i := by
  have u := (UnitEntryPeak.all o h).2 i
  have p := (UnitEntryBudget.bounds o h i).1
  unfold source bound
  split
  · exact ⟨div_nonneg (UnitEntry.pos o ..) (saved_pos.le.trans p),
      div_le_div₀ ((UnitEntry.pos o i 0).trans (u 0)) (u _) saved_pos p⟩
  · exact ⟨le_rfl,div_nonneg ((UnitEntry.pos o i 0).trans (u 0)) saved_pos.le⟩

theorem step (o : x%2=1) (h : Function.Injective (run x)) (i : ℕ) (a : ℤ) :
    row x (i+1) a / weight x (i+1) - row x i a / weight x i = source x (i+1) a := by
  unfold row source
  by_cases l : 0 ≤ (i:ℤ)+a
  · have m : 0 ≤ ((i+1:ℕ):ℤ)+a := by omega
    rw [if_pos m, if_pos m, if_pos l,
      show (((i+1:ℕ):ℤ)+a).toNat = ((i:ℤ)+a).toNat + 1 by omega]
    exact UnitEntryBudget.diff o h _ _
  rw [if_neg l,zero_div,sub_zero]
  by_cases m : 0 ≤ ((i+1:ℕ):ℤ)+a
  · rw [if_pos m, if_pos m,show (((i+1:ℕ):ℤ)+a).toNat = 0 by omega,f]
  rw [if_neg m,if_neg m,zero_div]

theorem decompose (o : x%2=1) (h : Function.Injective (run x)) (i : ℕ) (a : ℤ) :
    row x i a / weight x i = ∑ j ∈ range (i+1), source x j a := by
  induction i with
  | zero => simp [source, row, f, weight]
  | succ i ih =>
    rw [sum_range_succ,←ih,add_comm (_ / _) (source ..)]
    exact sub_eq_iff_eq_add.mp (step o h i a)

theorem budget (o : x%2=1) (h : Function.Injective (run x)) :
    Summable (bound x) := (UnitEntryPeak.all o h).1.div_const _

theorem inputs (o : x%2=1) (h : Function.Injective (run x)) (a : ℤ) :
    Summable (fun i => source x i a) :=
  Summable.of_nonneg_of_le (fun i => (control o h i a).1)
    (fun i => (control o h i a).2) (budget o h)

#print axioms step
#print axioms decompose
#print axioms inputs
end
end UnitProfile
