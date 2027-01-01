import UniformRate
namespace UniformBarrier
open Finset Classical PrimitiveRoots OddCharge WordCover OrbitWindows
noncomputable section
def flag (P : ℕ → Prop) (i : ℕ) : ℝ := if P i then 1 else 0

theorem tallySum (P : ℕ → Prop) (n : ℕ) :
    (tally P n:ℝ) = ∑ i ∈ range n, flag P i := by
  induction n with
  | zero => simp [tally,bill]
  | succ n ih =>
    unfold tally at *
    rw [bill,sum_range_succ,Nat.cast_add,ih]
    by_cases b : P n <;> simp [flag,bit,b]

def window (P : ℕ → Prop) (h u : ℕ) : ℝ :=
  (∑ i ∈ range (2^h), flag P (2^h+i+u)) / 2^h

theorem atZero (h : ℕ) : LeakSeries.term h = window Boundary h 0 := by
  unfold LeakSeries.term OrbitPower.shell window
  rw [tallySum,two_mul,sum_range_add]
  have e : (∑ i ∈ range (2^h), flag (fun t => 2^h ≤ t ∧ Boundary t) i) = 0 := by
    apply sum_eq_zero
    intro i m
    simp [flag,not_le.mpr (mem_range.mp m)]
  rw [e,zero_add]
  simp [flag]

def residue (d x : ℕ) := SummitResidue.Bad d (x%2^d)

theorem covers (d x : ℕ) : Boundary x → residue d x := fun b =>
  SummitResidue.project (OrbitBoundary.disjoint b.1 b.2 d d)

theorem dominates (d h u : ℕ) :
    window Boundary h u ≤ window (residue d) h u := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro i _
  by_cases p : Boundary (2^h+i+u)
  · simp [flag,p,covers d _ p]
  simp [flag,p]
  split <;> norm_num

theorem aligned (h : ℕ) : window (residue h) h 0 = frac h := by
  unfold window frac
  rw [tallySum]
  congr 1
  apply sum_congr rfl
  intro i m
  simp [flag,residue,Nat.add_comm (2^h) i,Nat.mod_eq_of_lt (mem_range.mp m)]

theorem shareBound (h : ℕ) : share h ∈ Set.Icc (0:ℝ) 1 := by
  unfold share
  refine ⟨div_nonneg (by unfold LeakSeries.term;positivity) (positive _),?_⟩
  rw [div_le_one (frac_pos h),atZero,←aligned]
  exact dominates _ _ _
end
end UniformBarrier
namespace UniformBarrier
open Finset Classical PrimitiveRoots
noncomputable section
theorem rotate (d D x : ℕ) (p : d≤D) :
    (∑ u ∈ range (2^D), flag (residue d) (x+u)) = 2^D * frac d := by
  have e : 2^D = 2^(D-d)*2^d := by rw [←pow_add,Nat.sub_add_cancel p]
  induction x with
  | zero =>
    simp only [zero_add]
    rw [← tallySum]
    conv_lhs => rw [e]
    rw [show residue d = (fun x => SummitResidue.Bad d (x%2^d)) from rfl,AdjacentSmall.repeatCount _ _ (Nat.two_pow_pos _) _,Nat.cast_mul]
    unfold frac
    push_cast
    rw [show (2:ℝ)^D=2^(D-d)*2^d by rw [←pow_add,Nat.sub_add_cancel p]]
    field_simp
  | succ x ih =>
    have a := sum_range_succ (fun i => flag (residue d) (x+i)) (2^D)
    rw [sum_range_succ' _ (2^D)] at a
    have b : flag (residue d) (x+2^D) = flag (residue d) x := by
      simp [flag,residue,e,Nat.add_mul_mod_self_right]
    simp only [Nat.add_zero,b,ih] at a
    simp only [Nat.succ_add,Nat.add_succ] at a ⊢
    exact add_right_cancel a

theorem average (d D h : ℕ) (p : d≤D) :
    (∑ u ∈ range (2^D), window (residue d) h u) = 2^D * frac d := by
  unfold window
  rw [←sum_div,sum_comm]
  simp only [rotate d D _ p,sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  field_simp
end
end UniformBarrier
namespace UniformBarrier
open Finset
noncomputable section
def depth (h : ℕ) := ((h+1)^2)^2
theorem quartic : Summable (fun h => frac (depth h)) := by
  have s := (summable_nat_add_iff 1).mpr ((Real.summable_one_div_nat_pow (p:=2)).mpr (by decide))
  have t := (exactRate depth (fun _ => 1) (by simp)).mpr
  simp only [one_mul] at t
  apply t
  apply Summable.of_nonneg_of_le _ _ s
  · intro i
    unfold scaleAt
    positivity
  intro i
  unfold scaleAt depth
  rw [pow_two ((i+1)^2),Nat.sqrt_eq]
  push_cast
  gcongr
  linarith

def charge (N u : ℕ) := ∑ h ∈ range N, window (residue (depth h)) h u

theorem commonShift : ∃ C : ℝ, ∀ N : ℕ, ∃ u < 2^depth N, charge N u ≤ C := by
  refine ⟨∑' h, frac (depth h),fun N => ?_⟩
  simp_rw [←mem_range]
  apply exists_le_of_sum_le (nonempty_range_iff.mpr (by positivity))
  unfold charge
  rw [sum_comm,sum_const,card_range,nsmul_eq_mul]
  push_cast
  have m : ∀ h ∈ range N, depth h ≤ depth N := by
    intro h a
    have := mem_range.mp a
    unfold depth
    gcongr
  rw [sum_congr rfl (fun h a => average (depth h) (depth N) h (m h a)),←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact quartic.sum_le_tsum _ (fun _ _ => positive _)
end
end UniformBarrier
#print axioms UniformBarrier.tallySum
#print axioms UniformBarrier.atZero
#print axioms UniformBarrier.covers
#print axioms UniformBarrier.dominates
#print axioms UniformBarrier.aligned
#print axioms UniformBarrier.shareBound
#print axioms UniformBarrier.rotate
#print axioms UniformBarrier.average
#print axioms UniformBarrier.quartic
#print axioms UniformBarrier.commonShift
