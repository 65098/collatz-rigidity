import GridColumn
namespace GridAverage
open Finset Classical CrossScale Clock24 GateTest FuseCount FuseWarm GridRate GridColumn
noncomputable section
variable {T r B N : ℕ} {X : ℕ → ℕ}

def W (r : ℕ) := 2^(r*r)
def errors (r y : ℕ) := ∑ v ∈ range (W r), diff (entry r y v) (proxy r y)
def countBad (r y : ℕ) := ∑ v ∈ range (W r), if Converges (entry r y v) then 0 else 1

theorem deviation (p : 0<r) : ∑ v ∈ range (W r), dev r v ≤ r*W r := by
  have eq (v : ℕ → ℕ) (m : ℕ) : OddCharge.bill v m = ∑ i ∈ range m, v i := by
    induction m with
    | zero => simp [OddCharge.bill]
    | succ m ih => rw [OddCharge.bill,ih,sum_range_succ]
  have b : ∑ v ∈ range (W r), dev r v * dev r v = r*r*W r := by
    simpa only [eq,zero_add,CentralSupport.cost,dev,W] using CentralSupport.variance (r*r) 0
  have f (v : ℕ) : 2*r*dev r v ≤ r*r+dev r v * dev r v := by
    nlinarith [sq_nonneg ((r:ℤ)-(dev r v:ℤ))]
  have g := sum_le_sum (s:=range (W r)) fun i _ => f i
  rw [←mul_sum,sum_add_distrib,b,sum_const,card_range,smul_eq_mul] at g
  apply Nat.le_of_mul_le_mul_left _ (show 0<2*r by omega)
  exact g.trans (by apply le_of_eq;ring)

theorem average (l : line X) (u : FuseTime.Ready T) (p : 0<r) (k : K T+51 ≤ r)
    (z : 2 ≤ B) (a : size (B*r) ≤ N) :
    B*(∑ i ∈ range N, errors r (X i)) ≤ 3076*N*W r := by
  have b := sum_le_sum (s:=range (W r)) fun v h =>
    column l u p k (Nat.mul_le_mul_right r z) a (mem_range.mp h)
  rw [←mul_sum,←mul_sum,sum_add_distrib,←mul_sum,←mul_sum,sum_const,card_range,smul_eq_mul] at b
  unfold errors
  rw [sum_comm]
  apply Nat.le_of_mul_le_mul_right _ p
  rw [mul_right_comm]
  apply b.trans
  apply le_trans (Nat.mul_le_mul_left (4*N) (Nat.add_le_add_left
    (Nat.mul_le_mul_left 256 (deviation p)) _))
  apply le_of_eq;ring

theorem bounded (r y : ℕ) : countBad r y ≤ W r := by
  have h : countBad r y ≤ ∑ _ ∈ range (W r), (1:ℕ) :=
    sum_le_sum fun i _ => by split <;> omega
  simpa using h

theorem point (r y : ℕ) :
    countBad r y * (W r-countBad r y) ≤ W r * errors r y := by
  have q := bounded r y
  by_cases e : Converges (proxy r y)
  · have h : errors r y = countBad r y := by
      unfold errors countBad
      apply sum_congr rfl
      intro v _
      by_cases j : Converges (entry r y v) <;> simp [diff,e,j]
    rw [h,mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.sub_le ..)
  · have h : countBad r y + errors r y = W r := by
      unfold errors countBad
      rw [←sum_add_distrib]
      calc
        _ = ∑ _ ∈ range (W r), (1:ℕ) := by
          apply sum_congr rfl
          intro v _
          by_cases j : Converges (entry r y v) <;> simp [diff,e,j]
        _ = _ := by simp
    exact Nat.mul_le_mul q (by omega)

theorem mixed (l : line X) (u : FuseTime.Ready T) (p : 0<r) (k : K T+51 ≤ r)
    (z : 2 ≤ B) (a : size (B*r) ≤ N) :
    B*(∑ i ∈ range N, countBad r (X i)*(W r-countBad r (X i))) ≤
      3076*N*W r*W r := by
  apply (Nat.mul_le_mul_left B (sum_le_sum fun i _ => point r (X i))).trans
  rw [←mul_sum,mul_left_comm, mul_comm (W r)]
  exact Nat.mul_le_mul_right _ (average l u p k z a)
#print axioms mixed
end
end GridAverage
