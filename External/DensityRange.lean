import DensitySquare

namespace DensityRange
open Finset Classical PortResidualBand PortResidualSpan PortResidualSum
open PortResidualCriterion CentralSupport
noncomputable section
variable {c l r m H : ℕ}

/-- Freeze certification independently of depth. Reachability only needs to
be checked up to the last possible central depth for each odd count. -/
def amount (c l r m H : ℕ) :=
  ∑ s ∈ keep c l r, (layer (min r (2*s+m)) H s).card * 3^(r-s)

theorem avg (q : 2*c*r ≤ m*m) (l H : ℕ) :
    ∑ d ∈ Icc l r, CentralSupport.window c d H * 3^(r-d) ≤
      (2*m+1)*amount c l r m H := by
  let f := fun s d => if cost d s ≤ 2*c*d then (layer d H s).card*3^(r-s) else 0
  have norm (d : ℕ) (b : d ≤ r) :
      CentralSupport.window c d H * 3^(r-d) = ∑ s ∈ range (r+1), f s d := by
    rw [center_eq,sum_mul]
    apply Eq.trans _ (sum_subset (range_mono (Nat.succ_le_succ b)) ?_)
    · apply sum_congr rfl
      intro s S
      have t := Nat.le_of_lt_succ (mem_range.mp S)
      unfold f
      split
      · rw [mul_assoc,←pow_add,show d-s+(r-d)=r-s by omega]
      simp
    intro s S T
    have e : layer d H s = ∅ := eq_empty_of_forall_notMem fun _ h =>
      T (mem_range.mpr (Nat.lt_succ_of_le (limits h).1))
    simp [f,e]
  rw [sum_congr rfl (fun d D => norm d (mem_Icc.mp D).2),sum_comm]
  unfold amount keep
  rw [mul_sum,sum_filter]
  apply sum_le_sum
  intro s S
  unfold f
  rw [←sum_filter]
  let J := (Icc l r).filter fun d => cost d s ≤ 2*c*d
  have clip {d} (D : d ∈ J) : d ≤ r ∧ d ∈ Icc (2*s-m) (2*s+m) := by
    obtain ⟨a,b⟩ := mem_filter.mp D
    exact ⟨(mem_Icc.mp a).2,centerRange b (mem_Icc.mp a).2 q⟩
  split
  · have size : J.card ≤ 2*m+1 := by
      apply (card_le_card (show J ⊆ Icc (2*s-m) (2*s+m) from fun _ D => (clip D).2)).trans
      rw [Nat.card_Icc]; omega
    apply le_trans _ (Nat.mul_le_mul_right _ size)
    rw [←smul_eq_mul J.card,←sum_const]
    apply sum_le_sum
    intro d D
    apply Nat.mul_le_mul_right
    apply card_le_card
    intro y Y
    obtain ⟨a,b⟩ := atLayer.mp Y
    exact atLayer.mpr ⟨lift a (le_min (clip D).1 (mem_Icc.mp (clip D).2).2),b⟩
  · rename_i h
    have e : J = ∅ := eq_empty_of_forall_notMem fun d D =>
      h ⟨d,(mem_filter.mp D).1,(mem_filter.mp D).2⟩
    unfold J at e
    rw [e,sum_empty]

theorem sufficient
    (p : ∀ c L : ℕ, ∃ l r m H, L < l ∧ 2*c*r ≤ m*m ∧
      K c*((2*m+1)*amount c l r m H) < (r+1-l)*3^r) :
    DensityTargets.ZeroLower := by
  apply DensityTargets.criterion.mpr
  intro x X
  by_contra E
  obtain ⟨c,L,g⟩ := CollatzDensity.necessaryCenter ⟨x,X,E⟩
  obtain ⟨l,r,m,H,w,q,u⟩ := p c L
  apply u.not_ge
  apply le_trans _ (Nat.mul_le_mul_left (K c) (avg q l H))
  rw [mul_sum,←Nat.card_Icc,←smul_eq_mul (Icc l r).card,←sum_const]
  apply sum_le_sum
  intro d D
  obtain ⟨a,b⟩ := mem_Icc.mp D
  have j := (g d (by omega)).trans (Nat.mul_le_mul_left _ (compareWindow c d H))
  rw [←mul_assoc]
  apply le_trans _ (Nat.mul_le_mul_right _ j)
  rw [←pow_add,Nat.add_sub_of_le b]

#print axioms avg
#print axioms sufficient
end
end DensityRange
