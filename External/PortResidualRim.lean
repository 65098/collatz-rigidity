-- Lean 4.30.0-rc2
import PortResidualSum
namespace PortResidualRim
open Finset Classical WordClasses CrossScale Clock24 FoldShell HeightGain
open CentralSupport CoverProgress TernaryBand
noncomputable section
variable {d s H y c : ℕ}

open PortResidualBand PortResidualSpan PortResidualSum
variable {l r m a : ℕ}
def rim (d H s : ℕ) := (layer d H s).filter fun y => 2*3^s≤y
def core (d H s : ℕ) := (layer d H s).filter fun y => y<2*3^s
theorem costRim (d H s : ℕ) : 2^s*(rim d H s).card≤2*3^s := by
  have u : rim d H s ⊆ Icc (2*3^s) (2*3^s+3^s/2^s) := by
    intro y Y
    obtain ⟨g,h⟩ := mem_filter.mp Y
    have w := (Nat.le_div_iff_mul_le (by positivity : 0<2^s)).mpr
      ((mul_comm ..).trans_le (limits g).2.2)
    exact mem_Icc.mpr ⟨h,by omega⟩
  have h := card_le_card u
  rw [Nat.card_Icc,add_assoc,Nat.add_sub_cancel_left] at h
  have w := Nat.mul_le_mul_left (2^s) h
  rw [mul_add,mul_one] at w
  have := Nat.mul_div_le (3^s) (2^s)
  have := Nat.pow_le_pow_left (by decide : 2≤3) s
  omega
def baseBill (c l r : ℕ) :=
  ∑ s∈keep c l r,(core r (2*2^l) s).card*3^(r-s)
theorem trim (q : 2*c*r≤m*m) (u : 2*a+m≤l) :
    2^a*billAt c l r≤2^a*baseBill c l r+(r+1)*(2*3^r) := by
  have size : (keep c l r).card≤r+1 :=
    (card_le_card (filter_subset ..)).trans (card_range _).le
  apply le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_right (2*3^r) size) _)
  unfold billAt baseBill
  rw [mul_sum,mul_sum,←smul_eq_mul (keep c l r).card,←sum_const,←sum_add_distrib]
  apply sum_le_sum
  intro s S
  obtain ⟨j,d,D,h⟩ := mem_filter.mp S
  have t : s≤r := Nat.le_of_lt_succ (mem_range.mp j)
  have x := (mem_Icc.mp (centerRange h (mem_Icc.mp D).2 q)).2
  have y := (mem_Icc.mp D).1
  have w := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2)
    (by omega : a≤s))).trans (costRim r (2*2^l) s)
  have v : (layer r (2*2^l) s).card =
      (core r (2*2^l) s).card+(rim r (2*2^l) s).card := by
    simpa [core,rim] using (card_filter_add_card_filter_not
      (s:=layer r (2*2^l) s) (fun z => z<2*3^s)).symm
  rw [v,add_mul,mul_add]
  apply Nat.add_le_add_left
  rw [←mul_assoc]
  apply (Nat.mul_le_mul_right _ w).trans
  rw [mul_assoc,←pow_add,Nat.add_sub_of_le t]
#print axioms trim
end
end PortResidualRim
