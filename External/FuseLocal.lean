import FuseShift
import BoundaryDensity
namespace FuseLocal
open Finset Classical FuseWarm FuseFamily FuseShift FuseTime GateTest
noncomputable section
variable {T R B x N q : ℕ} {A : Tags}

def rootSet (x N : ℕ) := (range N).filter fun j => ¬Converges (x+j)
def good (A : Tags) (y : ℕ) := (A.filter fun i => Converges (FuseFamily.map i y)).card
def poor (A : Tags) (q y : ℕ) := q*good A y < A.card
def sparse (A : Tags) (q x N : ℕ) := (range N).filter fun j => poor A q (x+j)
def scale (B R : ℕ) := 2^((B*B+50)*(R*R))

theorem tally (x N : ℕ) : (rootSet x N).card =
    PrimitiveRoots.tally (fun i => ¬Converges (x+i)) N := by
  unfold rootSet PrimitiveRoots.tally
  induction N with
  | zero => simp [OddCharge.bill]
  | succ N ih =>
    rw [range_add_one,OddCharge.bill,←ih]
    by_cases h : Converges (x+N) <;> simp [filter_insert,WordCover.bit,h,mem_filter]

theorem point (A : Tags) (q y : ℕ) :
    (if ¬Converges y then A.card else 0) ≤
      (if poor A q y then A.card else 0)+q*amount A y := by
  by_cases e : Converges y
  · simp [e]
  have f : good A y = amount A y := by
    unfold good amount
    congr 1
    ext i
    simp [event,e,FuseFamily.map]
  by_cases l : poor A q y
  · simp [l,e]
  rw [if_neg l,zero_add,if_pos e,←f]
  exact le_of_not_gt l

theorem count (A : Tags) (q x N : ℕ) :
    (rootSet x N).card*(A.card:ℝ) ≤ (sparse A q x N).card*(A.card:ℝ) +
      q*(∑ j ∈ range N, (amount A (x+j):ℝ)) := by
  have a := sum_le_sum (s:=range N) (fun j _ => point A q (x+j))
  rw [sum_add_distrib,←mul_sum,←sum_filter,←sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at a
  unfold rootSet sparse
  exact_mod_cast a

theorem clockEq (B R : ℕ) : scale B R = 2^(clock (B*R) R) := by
  unfold scale clock
  congr 1;ring

/-- The lower threshold on R is independent of B and the chosen family. -/
theorem budget (u : Ready T) (p : 0 < B) (r : K T+51 ≤ R)
    (a : scale B R ≤ N) (f : inBox A R) :
    (B:ℝ)*(∑ j ∈ range N, (amount A (x+j):ℝ)) ≤ 514*N*A.card := by
  have v : 0 < (R:ℝ) := by unfold K at r;linarith [Nat.cast_nonneg (α:=ℝ) T]
  rw [clockEq] at a
  have t := average (x:=x) u (by exact_mod_cast mul_pos (show 0 < (B:ℝ) by positivity) v) f a
  have z : price T R ≤ 257*R := by unfold price;linarith
  rw [Nat.cast_mul] at t
  apply le_of_mul_le_mul_left _ v
  linarith only [t,mul_le_mul_of_nonneg_left z (show 0 ≤ (N:ℝ)*A.card by positivity)]

theorem upper (u : Ready T) (p : 0 < B) (r : K T+51 ≤ R) (a : scale B R ≤ N)
    (f : inBox A R) (v : A.Nonempty) (q x : ℕ) :
    B*(rootSet x N).card ≤ B*(sparse A q x N).card + 514*q*N := by
  have j := mul_le_mul_of_nonneg_left (count A q x N) (Nat.cast_nonneg (α:=ℝ) B)
  have t := mul_le_mul_of_nonneg_left (budget (x:=x) u p r a f) (Nat.cast_nonneg (α:=ℝ) q)
  have s : (0:ℝ)<A.card := by exact_mod_cast card_pos.mpr v
  suffices e : (B:ℝ)*(rootSet x N).card ≤ B*(sparse A q x N).card + 514*q*N by exact_mod_cast e
  apply le_of_mul_le_mul_right _ s
  linarith only [j,t]
#print axioms upper
end
end FuseLocal
