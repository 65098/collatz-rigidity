import CapFloor
import RecordTail

/-! The exponential tail removes the logarithm from the number of
eligible shortcut clocks while retaining the logarithmic per-letter cap. -/
namespace CapFloor
open Finset Filter UnitWord UnitTail UnitBudgetWords StreamEdge CapCylinder CapChoice
noncomputable section

theorem reduce {A : Finset (List ℕ)} {m W : ℕ} (s : A ⊆ cube m W) (y : ℕ) :
    op A (rho 0) y ≤ op (A.filter (fun w => w.sum ≤ 10*m)) (rho 0) y + (1/2:ℝ)^m := by
  let p := fun w : List ℕ => w.sum ≤ 10*m
  have b := RecordTail.general (A:=A.filter (fun w => ¬p w)) (Nat.zero_le m) (by
    intro w hw
    obtain ⟨u,t⟩ := mem_filter.mp hw
    obtain ⟨a,l⟩ := mem_cube.mp (s u)
    exact ⟨a,fun z hz => (l z hz).1,lt_of_not_ge t⟩) y
  have e := sum_filter_add_sum_filter_not A p (fun w => kernel w (rho 0) y)
  unfold op at b ⊢
  exact e.ge.trans (add_le_add le_rfl b)

theorem linear_clock {A : Finset (List ℕ)} {m W : ℕ} (s : A ⊆ cube m W) (y : ℕ) :
    ∃ d : ℕ, m ≤ d ∧ d ≤ 10*m ∧
      op A (rho 0) y ≤ ((9*(m:ℝ)+1) * op (fixed A d) (rho 0) y) + (1/2:ℝ)^m := by
  let U := A.filter (fun w => w.sum ≤ 10*m)
  let F := fun d => op (fixed A d) (rho 0) y
  obtain ⟨d,h,l⟩ := exists_max_image (Icc m (10*m)) F (nonempty_Icc.mpr (by omega))
  have u : ∀ w ∈ U, w.sum ∈ Icc m (10*m) := by
    intro w hw
    obtain ⟨e,b⟩ := mem_filter.mp hw
    obtain ⟨r,p⟩ := mem_cube.mp (s e)
    exact mem_Icc.mpr ⟨r ▸ (span p).1,b⟩
  refine ⟨d,(mem_Icc.mp h).1,(mem_Icc.mp h).2,(reduce s y).trans (add_le_add ?_ le_rfl)⟩
  have b := sum_le_sum l
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,show 10*m+1-m=9*m+1 by omega] at b
  push_cast at b
  change op U _ _ ≤ _
  rw [op,←sum_fiberwise_of_maps_to (g:=List.sum) (t:=Icc m (10*m)) u]
  apply le_trans _ b
  apply sum_le_sum
  intro k _
  exact UnitBudgetCut.subset (A:=fixed U k) (B:=fixed A k)
    (fun w hw => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hw).1).1,(mem_filter.mp hw).2⟩) 0 y

theorem linear :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℕ, y%2=1 → ¬3∣y → ∀ x : ℕ,
      ∃ e d : ℕ, CapSix.valid y e ∧ CapSix.root y e ≠ x ∧
        n+1 ≤ d ∧ d ≤ 10*(n+1) ∧ (3/128*c)/(9*((n:ℝ)+1)+1) ≤
          op (fixed (branch n (V n) e) d) (rho 0) y := by
  have p : 0 < 3/128*c := mul_pos (by norm_num) c_pos
  have u := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)
  filter_upwards [u.eventually (gt_mem_nhds p)] with n h y o a x
  obtain ⟨e,b,w,s,l⟩ := branch_lower o a x n
  obtain ⟨d,t,r,k⟩ := linear_clock s y
  refine ⟨e,d,b,w,t,r,?_⟩
  rw [div_le_iff₀ (by positivity)]
  rw [pow_succ,Nat.cast_succ] at k
  linarith only [k,l,h,p]

#print axioms linear_clock
#print axioms linear
end
end CapFloor
