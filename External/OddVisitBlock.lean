import OddVisitCenter
namespace OddVisitBlock
open Finset Classical PortResidualBand PortResidualSpan PortResidualSum
open OddVisitBudget OddVisitCenter
noncomputable section
variable {c l r m H : ℕ}

def charge (c d H s : ℕ) (F : Finset ℕ) : ℝ :=
  if CentralSupport.cost d s ≤ 2*c*d ∧ s ∉ F then ((layer d H s).card:ℝ)/3^s else 0

def pool (r m H s : ℕ) : ℝ := ((layer (min r (2*s+m)) H s).card:ℝ)/3^s

theorem unpack (F : Finset ℕ) (c d H : ℕ) (b : d ≤ r) :
    (window F H c d:ℝ)/3^d = ∑ s ∈ range (r+1), charge c d H s F := by
  rw [OddVisitCenter.expand,Nat.cast_sum,sum_div]
  apply Eq.trans _ (sum_subset (range_mono (Nat.succ_le_succ b)) ?_)
  · apply sum_congr rfl
    intro s S
    have t := Nat.le_of_lt_succ (mem_range.mp S)
    unfold charge
    split
    · rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
        show (3:ℝ)^d = 3^s * 3^(d-s) by rw [←pow_add,Nat.add_sub_of_le t],
        mul_div_mul_right _ _ (by positivity)]
    simp
  intro s S T
  have e : layer d H s = ∅ := eq_empty_of_forall_notMem fun _ h =>
    T (mem_range.mpr (Nat.lt_succ_of_le (limits h).1))
  simp [charge,e]

theorem avg (F : Finset ℕ) (q : 2*c*r ≤ m*m) (l H : ℕ) :
    ∑ d ∈ Icc l r, (window F H c d:ℝ)/3^d ≤
      (2*(m:ℝ)+1)*∑ s ∈ keep c l r \ F, pool r m H s := by
  rw [sum_congr rfl (fun d D => unpack F c d H (mem_Icc.mp D).2),sum_comm]
  have e : keep c l r \ F = (range (r+1)).filter
      (fun s => (∃ d ∈ Icc l r, CentralSupport.cost d s ≤ 2*c*d) ∧ s ∉ F) := by
    ext; simp [keep,and_assoc]
  rw [e,mul_sum,sum_filter]
  apply sum_le_sum
  intro s S
  unfold charge
  rw [←sum_filter]
  let J := (Icc l r).filter fun d => CentralSupport.cost d s ≤ 2*c*d ∧ s ∉ F
  have clip {d} (D : d ∈ J) : d ≤ r ∧ d ∈ Icc (2*s-m) (2*s+m) := by
    obtain ⟨a,b⟩ := mem_filter.mp D
    exact ⟨(mem_Icc.mp a).2,centerRange b.1 (mem_Icc.mp a).2 q⟩
  split
  · have size : J.card ≤ 2*m+1 := by
      apply (card_le_card (show J ⊆ Icc (2*s-m) (2*s+m) from fun _ D => (clip D).2)).trans
      rw [Nat.card_Icc]; omega
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (show (J.card:ℝ) ≤ 2*m+1 by exact_mod_cast size) (by unfold pool;positivity))
    rw [←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro d D
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro y Y
    obtain ⟨a,b⟩ := atLayer.mp Y
    exact atLayer.mpr ⟨lift a (le_min (clip D).1 (mem_Icc.mp (clip D).2).2),b⟩
  · rename_i h
    have e : J = ∅ := eq_empty_of_forall_notMem fun d D =>
      h ⟨⟨d,(mem_filter.mp D).1,(mem_filter.mp D).2.1⟩,(mem_filter.mp D).2.2⟩
    unfold J at e
    rw [e,sum_empty]

theorem lower (F : Finset ℕ) (q : 2*c*r ≤ m*m) (H : ℕ)
    (h : ∀ d ∈ Icc l r, 0 < d ∧ 2^d ≤ c * FoldShell.sum FoldShell.live (2^d) (2^d)) :
    ((Icc l r).card:ℝ) ≤ 8*c*F.card +
      K c * (2*(m:ℝ)+1) * ∑ s ∈ keep c l r \ F, pool r m H s := by
  have a := sum_le_sum (s:=Icc l r) (fun d D => point F H (h d D).1 (h d D).2)
  rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,←mul_sum,←mul_sum] at a
  apply a.trans
  have b := mul_le_mul_of_nonneg_left (visits F l r) (by positivity : (0:ℝ) ≤ 4*c)
  have v := mul_le_mul_of_nonneg_left (avg F q l H) (Nat.cast_nonneg (α:=ℝ) (K c))
  linarith only [b,v]

#print axioms lower
end
end OddVisitBlock
