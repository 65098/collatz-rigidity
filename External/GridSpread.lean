import GridAverage
namespace GridSpread
open Finset Classical GateTest GridColumn GridAverage PrimitiveRoots
noncomputable section

def squareGap (x y : ℕ) := (x-y)^2+(y-x)^2
def spread (N : ℕ) (f : ℕ → ℕ) :=
  ∑ i ∈ range N, ∑ j ∈ range N, squareGap (f i) (f j)
def rows (N r i : ℕ) := countBad r (N+i)

theorem identity (w x y : ℕ) (a : x ≤ w) (b : y ≤ w) :
    squareGap x y + x*(w-x) + y*(w-y) = x*(w-y)+y*(w-x) := by
  unfold squareGap
  rcases le_total x y with h|h
  · rw [Nat.sub_eq_zero_of_le h]
    zify [a,b,h];ring
  · rw [Nat.sub_eq_zero_of_le h]
    zify [a,b,h];ring

theorem split (N w : ℕ) (f : ℕ → ℕ) (h : ∀ i, f i ≤ w) :
    spread N f + 2*N*(∑ i ∈ range N, f i*(w-f i)) =
      2*(∑ i ∈ range N, f i)*(∑ i ∈ range N, (w-f i)) := by
  have g := sum_congr (s₁:=range N) rfl fun i _ =>
    sum_congr (s₁:=range N) rfl fun j _ => identity w (f i) (f j) (h i) (h j)
  simp only [sum_add_distrib,sum_const,card_range,smul_eq_mul,←mul_sum,←sum_mul] at g
  unfold spread
  linarith only [g]

theorem blocks (m w : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ range (m*w), f i = ∑ i ∈ range m, ∑ j ∈ range w, f (i*w+j) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

theorem tallySum (P : ℕ → Prop) (m : ℕ) :
    tally P m = ∑ i ∈ range m, if P i then 1 else 0 := by
  unfold tally
  induction m with
  | zero => simp [OddCharge.bill]
  | succ m ih =>
    rw [OddCharge.bill,ih,sum_range_succ]
    by_cases e : P m <;> simp [WordCover.bit,e]

theorem partition (N r : ℕ) :
    tally (fun i => ¬Converges (N*W r+i)) (N*W r) = (∑ i ∈ range N, rows N r i) ∧
    tally (fun i => Converges (N*W r+i)) (N*W r) = ∑ i ∈ range N, (W r-rows N r i) := by
  have e (i j : ℕ) : N*W r+(i*W r+j) = entry r (N+i) j := by unfold entry W;ring
  constructor
  · rw [tallySum,blocks]
    unfold rows countBad
    simp only [e,ite_not]
  · rw [tallySum,blocks]
    apply sum_congr rfl
    intro i _
    suffices z : (∑ j ∈ range (W r), if Converges (N*W r+(i*W r+j)) then 1 else 0) +
        rows N r i = W r by omega
    unfold rows countBad
    rw [←sum_add_distrib]
    calc
      _ = ∑ _ ∈ range (W r), (1:ℕ) := by
        apply sum_congr rfl
        intro j _
        rw [e]
        split <;> rfl
      _ = _ := by simp
#print axioms partition
end
end GridSpread
