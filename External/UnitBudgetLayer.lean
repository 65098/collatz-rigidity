import PeriodAtom

/-! Finite truncation of the inverse Syracuse kernel at one odd step. -/
namespace UnitBudgetLayer
open Finset StreamEdge SyracuseBalance PeriodMoment PeriodResidue PeriodAtom CrossScale
noncomputable section

theorem branch_exact (n y : ℕ) (h : 2*y % 3 = 1) :
    branch n y = rho n ((2*y-1)/3) := by
  let x := (2*y-1)/3
  have o : x%2=1 := by unfold x; omega
  have e : T x = y := by unfold T x; split <;> omega
  let r := rep (x : Z n)
  have u : r ∈ period n := rep_mem _
  have q : (T r : Z (n+1)) = (y : Z (n+1)) := by
    rw [SyracusePair.up n r (mem_period.mp u).2.2, show (r : Z n) = x from cast_rep _,
      ← SyracusePair.up n x o, e]
  rw [branch, sum_eq_single_of_mem r u, if_pos q]
  · unfold rho
    rw [show (r : Z n) = x from cast_rep _]
  intro z hz ne
  apply if_neg
  intro f
  have g : T z = T r := (PeriodFlow.cast_iff hz (PeriodFlow.target u)).mp
    ((SyracusePair.up n z (mem_period.mp hz).2.2).symm.trans (f.trans q.symm))
  have a := (mem_period.mp hz).2.2
  have b := (mem_period.mp u).2.2
  unfold T at g
  split at g <;> split at g <;> omega

def term (n y e : ℕ) : ℝ :=
  if 2^e*y%3=1 then (3/(2:ℝ)^e) * rho n ((2^e*y-1)/3) else 0

theorem term_nonneg (n y e : ℕ) : 0 ≤ term n y e := by
  unfold term
  split
  · exact mul_nonneg (by positivity) (StreamEdge.pos ..)
  · exact le_rfl

theorem step (n y j : ℕ) :
    term n y (j+1) + rho (n+1) (2^(j+1)*y)/(2:ℝ)^(j+1) =
      rho (n+1) (2^j*y)/(2:ℝ)^j := by
  rw [term, pow_succ' 2 j, mul_assoc, pow_succ' (2:ℝ) j]
  have b := PeriodAtom.step n (2^j*y)
  split
  · next h =>
      rw [branch_exact _ _ h] at b
      field_simp
      linarith only [b]
  · next h =>
      rw [no_branch _ _ (by omega)] at b
      field_simp
      linarith only [b]

theorem truncated (n y L : ℕ) :
    (∑ j ∈ range L, term n y (j+1)) + rho (n+1) (2^L*y)/(2:ℝ)^L =
      rho (n+1) y := by
  induction L with
  | zero => simp
  | succ j ih => rw [sum_range_succ, add_assoc, step, ih]

theorem bound (n y : ℕ) (E : Finset ℕ) (p : ∀ e ∈ E, 0 < e) :
    (∑ e ∈ E.filter (fun e => 2^e*y%3=1), (3/(2:ℝ)^e)*rho n ((2^e*y-1)/3)) ≤
      rho (n+1) y := by
  let L := E.sup id
  have sub : E ⊆ (range L).image (fun j => j+1) := by
    intro e he
    have a : e ≤ L := le_sup (f:=id) he
    have b := p e he
    exact mem_image.mpr ⟨e-1,mem_range.mpr (by omega),by omega⟩
  rw [sum_filter]
  change (∑ e ∈ E, term n y e) ≤ _
  apply le_trans (sum_le_sum_of_subset_of_nonneg sub (fun e _ _ => term_nonneg n y e))
  rw [sum_image (by intro i _ j _ h; dsimp at h; omega)]
  exact (le_add_of_nonneg_right (div_nonneg (StreamEdge.pos ..) (by positivity))).trans
    (truncated n y L).le

#print axioms branch_exact
#print axioms truncated
#print axioms bound
end
end UnitBudgetLayer
