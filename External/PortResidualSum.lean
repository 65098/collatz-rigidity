-- Lean 4.30.0-rc2
import PortResidualSpan
namespace PortResidualSum
open Finset Classical WordClasses CrossScale Clock24 FoldShell HeightGain
open CentralSupport CoverProgress TernaryBand
noncomputable section
variable {d s H y c : ℕ}

open PortResidualBand PortResidualSpan
variable {l r m : ℕ}
def charge (c d s : ℕ) :=
  if CentralSupport.cost d s≤2*c*d then (layer d (2*2^d) s).card else 0
theorem normalize (c : ℕ) (b : d≤r) :
    CentralSupport.window c d (2*2^d)*3^(r-d) =
      ∑ s∈range (r+1),charge c d s*3^(r-s) := by
  rw [center_eq,sum_mul]
  apply Eq.trans _ (sum_subset (range_mono (Nat.succ_le_succ b)) ?_)
  · apply sum_congr rfl
    intro s S
    have t : s≤d := Nat.le_of_lt_succ (mem_range.mp S)
    unfold charge
    split
    · rw [mul_assoc,←pow_add,show d-s+(r-d)=r-s by omega]
    simp
  intro s S T
  have e : layer d (2*2^d) s=∅ := eq_empty_of_forall_notMem fun _ h =>
    T (mem_range.mpr (Nat.lt_succ_of_le (limits h).1))
  simp [charge,e]
def keep (c l r : ℕ) :=
  (range (r+1)).filter fun s => ∃ d∈Icc l r,CentralSupport.cost d s≤2*c*d
def billAt (c l r : ℕ) :=
  ∑ s∈keep c l r,(layer r (2*2^l) s).card*3^(r-s)
theorem one (q : 2*c*r≤m*m) (s l : ℕ) :
    ∑ d∈Icc l r,charge c d s ≤ (2*m+1)*(layer r (2*2^l) s).card := by
  let J := (Icc l r).filter fun d => CentralSupport.cost d s≤2*c*d
  have u : J.card≤2*m+1 := by
    apply le_trans (b:=(Icc (2*s-m) (2*s+m)).card)
    · apply card_le_card
      intro d D
      obtain ⟨g,h⟩ := mem_filter.mp D
      exact centerRange h (mem_Icc.mp g).2 q
    rw [Nat.card_Icc];omega
  unfold charge
  rw [←sum_filter]
  apply le_trans _ (Nat.mul_le_mul_right _ u)
  rw [←smul_eq_mul J.card,←sum_const]
  apply sum_le_sum
  intro d D
  obtain ⟨a,b⟩ := mem_Icc.mp (mem_filter.mp D).1
  exact card_le_card (block a b)
theorem bound (q : 2*c*r≤m*m) :
    ∑ d∈Icc l r,CentralSupport.window c d (2*2^d)*3^(r-d) ≤
      (2*m+1)*billAt c l r := by
  rw [sum_congr rfl (fun d D => normalize c (mem_Icc.mp D).2),sum_comm]
  unfold billAt keep
  rw [mul_sum,sum_filter]
  apply sum_le_sum
  intro s S
  rw [←sum_mul]
  split
  · rw [←mul_assoc];exact Nat.mul_le_mul_right _ (one q s l)
  · rename_i h
    push Not at h
    have v : ∀ d∈Icc l r,charge c d s=0 := fun d D => if_neg (h d D).not_ge
    rw [sum_eq_zero v,zero_mul]
#print axioms bound
end
end PortResidualSum
