import NetCompact
namespace NetReserve
open Finset Classical CrossScale NetCharge NetFinite NetGraph StreamCost StreamEdge
open SyracuseSmooth Filter Topology
noncomputable section
variable {k : ℕ} {S : Finset ℕ}

def reserve (k : ℕ) : ℝ := 512*C/(k:ℝ)^5 + 600*(3/16:ℝ)^k

theorem drop (p : 1 ≤ k) : price k + reserve (k+1) ≤ reserve k := by
  have u : (1:ℝ) ≤ k := by exact_mod_cast p
  have y : 0 < (k:ℝ) := by linarith
  have w : (k:ℝ)^4*(k+1) ≤ (k+1:ℝ)^5 := by
    rw [pow_succ _ 4]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ y.le (by linarith) _) (by positivity)
  have c : 0 ≤ C := by unfold C;positivity
  have a : 512*C/(k+1:ℝ)^5 ≤ 512*C/((k:ℝ)^4*(k+1)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) w
  have b : 256*(C/(k:ℝ)^6) + 512*C/((k:ℝ)^4*(k+1)) ≤ 512*C/(k:ℝ)^5 := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left u c]
  unfold price err reserve
  rw [Nat.cast_succ,pow_succ (3/16:ℝ)]
  linarith only [a,b,show 0 ≤ (3/16:ℝ)^k by positivity]

theorem decay : Tendsto reserve atTop (𝓝 0) := by
  have a : Tendsto (fun k : ℕ => 512*C/(k:ℝ)^5) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (5:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have b := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/16)
    (by norm_num : (3/16:ℝ) < 1)).const_mul 600
  simpa only [mul_zero,add_zero] using a.add b

theorem ringCost (p : 1≤k)
    (a : ∀ y ∈ S, threshold k ≤ y ∧ y < threshold (k+1)) :
    value S ≤ price k + price (k+1) := by
  have d (x) (v : x ∈ pre S) : 0<x ∧ (band x=k ∨ band x=k+1) := by
    obtain ⟨l,r⟩ := a _ ((inverse x S).mp v)
    unfold threshold T at l r
    have j : 2^(4*k) ≤ x := by split at l <;> omega
    have g : x < 2^(4*(k+2)) := by
      rw [show 4*(k+2)=4*(k+1)+4 by omega,pow_add]
      split at r <;> omega
    have q := (Nat.two_pow_pos _).trans_le j
    have := (Nat.le_log2 q.ne').mpr j
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp ((Nat.log2_self_le q.ne').trans_lt g)
    unfold band
    omega
  have f := StreamCost.row (S:=(pre S).filter (fun x => band x=k)) p
    (fun x v => ⟨(d x (mem_filter.mp v).1).1,(mem_filter.mp v).2⟩)
  have g := StreamCost.row (S:=(pre S).filter (fun x => ¬band x=k)) (by omega : 1 ≤ k+1)
    (fun x v => ⟨(d x (mem_filter.mp v).1).1,(d x (mem_filter.mp v).1).2.resolve_left (mem_filter.mp v).2⟩)
  have y := add_le_add f g
  rw [sum_filter_add_sum_filter_not] at y
  unfold delta at y
  rw [sum_sub_distrib] at y
  have w := StreamFlow.collect (A:=pre S) (B:=S)
    (fun x v => lt_of_lt_of_le (by unfold threshold;positivity) (a x v).1)
    (fun x v => (inverse x S).mp v)
  rw [value,account]
  unfold StreamPush.amount
  linarith only [w,y]

theorem increment (p : 1 ≤ k) :
    opt (threshold (k+1)) ≤ opt (threshold k) + (price k+price (k+1)) := by
  let N := threshold k
  let S := winner (threshold (k+1))
  have h : legal (threshold (k+1)) S := feasible _
  have l : N ≤ threshold (k+1) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  have c : legal N (S ∩ range N) := by
    refine ⟨inter_subset_right,fun v => h.2.1 (mem_inter.mp v).1,
      fun v => h.2.2.1 (mem_inter.mp v).1,?_⟩
    intro x a b
    simp only [mem_inter,mem_range,a,b,and_true]
    exact h.2.2.2 x (a.trans_le l) (b.trans_le l)
  have r : ∀ y ∈ S \ (S ∩ range N), threshold k ≤ y ∧ y < threshold (k+1) := by
    intro y v
    obtain ⟨a,b⟩ := Finset.mem_sdiff.mp v
    exact ⟨le_of_not_gt (fun t => b (mem_inter.mpr ⟨a,mem_range.mpr t⟩)),mem_range.mp (h.1 a)⟩
  change value S ≤ opt N + _
  rw [add_comm]
  have w : value (S \ (S ∩ range N)) + value (S ∩ range N) = value S :=
    sum_sdiff (f:=NetCharge.charge) inter_subset_left
  rw [←w]
  exact add_le_add (ringCost p r) (dominates c)
#print axioms increment
end
end NetReserve
