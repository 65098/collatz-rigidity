import NetCharge
namespace NetSum
open Finset Classical NetCharge StreamCost Filter Topology
noncomputable section

def cap : ℝ := (∑ y ∈ range 32, |charge y|) + tail 1

theorem ceiling (S : Finset ℕ) : ∑ y ∈ S, charge y ≤ cap := by
  have f : ∀ y ∈ S \ range 32, 2*2^(4*1) ≤ y := by
    intro y v
    have := (mem_sdiff.mp v).2
    rw [mem_range] at this
    norm_num;omega
  have e : ∑ y ∈ S ∩ range 32, charge y ≤ ∑ y ∈ range 32, |charge y| :=
    (sum_le_sum fun _ _ => le_abs_self _).trans
      (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => abs_nonneg _))
  have g := sum_sdiff (f:=charge) (show S ∩ range 32 ⊆ S from inter_subset_left)
  rw [show S \ (S ∩ range 32) = S \ range 32 by ext;simp] at g
  unfold cap
  linarith only [upper (by decide : 1≤1) f,e,g]

theorem absolute : Summable fun y => |charge y| := by
  apply summable_of_sum_le (c:=2*cap+TimedStock.C) (fun _ => abs_nonneg _)
  intro S
  let b := S.sup id + 8
  let A := range (2^(b+1))
  have v : S ⊆ A := by
    intro x h
    have g : x ≤ S.sup id := le_sup (f:=id) h
    exact mem_range.mpr (lt_trans (by unfold b;omega : x < b+1) Nat.lt_two_pow_self)
  apply (sum_le_sum_of_subset_of_nonneg v (fun _ _ _ => abs_nonneg (charge _))).trans
  have h : ∑ y ∈ A, |charge y| = 2 * ∑ y ∈ A.filter (fun y => 0 ≤ charge y), charge y -
      ∑ y ∈ A, charge y := by
    rw [sum_filter,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro y _
    split
    · rw [abs_of_nonneg (by assumption)];ring
    · rw [abs_of_neg (by linarith)];ring
  have u : -TimedStock.C ≤ ∑ y ∈ A, charge y := lower (by unfold b;omega)
  linarith only [h,u,ceiling (A.filter fun y => 0 ≤ charge y)]

def part (P : ℕ → Prop) (y : ℕ) : ℝ := if P y then charge y else 0
def net (P : ℕ → Prop) : ℝ := ∑' y, part P y

theorem paid (P : ℕ → Prop) : Summable (part P) := by
  apply Summable.of_norm_bounded absolute
  intro y
  unfold part
  split <;> simp

theorem small {P : ℕ → Prop} {k : ℕ} (p : 1 ≤ k) (l : ∀ y, P y → 2*2^(4*k) ≤ y) :
    net P ≤ tail k := by
  apply le_of_tendsto ((paid P).hasSum.tendsto_sum_nat)
  filter_upwards with N
  simp only [part,←sum_filter]
  exact upper p (fun _ a => l _ (mem_filter.mp a).2)
#print axioms absolute
end
end NetSum
