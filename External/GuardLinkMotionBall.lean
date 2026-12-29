-- Lean 4.30.0-rc2. Count near agree to any cumulative odd-count sequence.
import GuardLinkMergeContrast
namespace GuardLinkMotionBall
open Clock24 CrossScale Finset ForestGateFamily GuardPackShape
def agree (f : ℕ → ℕ) (x d : ℕ) :=
  ((range d).filter (fun i => odds x (i+1)=f (i+1))).card

theorem recur (f : ℕ → ℕ) (x d : ℕ) :
    agree f x (d+1)=agree f x d + if odds x (d+1)=f (d+1) then 1 else 0 := by
  unfold agree
  rw [range_add_one,filter_insert]
  have h : d∉(range d).filter (fun i => odds x (i+1)=f (i+1)) := by simp
  split <;>simp [h]

theorem same (f : ℕ → ℕ) (x d : ℕ) : agree f (x+2^d) d=agree f x d := by
  apply congrArg Finset.card
  apply filter_congr
  intro i I
  have e : i+1≤d := mem_range.mp I
  have w := (DeepFork.shadow x (2^(d-(i+1))) (i+1)).1
  rw [←pow_add,Nat.add_sub_of_le e] at w
  rw [w]

theorem step (f : ℕ → ℕ) (x d : ℕ) :
    1024^agree f x (d+1)+1024^agree f (2^d+x) (d+1)≤1025*1024^agree f x d := by
  have h := DeepFork.shadow x 1 d
  simp only [mul_one] at h
  obtain ⟨k,e⟩ := (show Odd (3:ℕ) from ⟨1,rfl⟩).pow (n:=odds x d)
  have ne : odds x (d+1)≠odds (x+2^d) (d+1) := by rw [odds,odds,h.1,h.2];omega
  rw [add_comm (2^d),recur,recur,same]
  split_ifs <;>simp only [add_zero,pow_succ] <;>omega

theorem mass (f : ℕ → ℕ) (d : ℕ) :
    ∑ x∈range (2^d), 1024^agree f x d ≤ 1025^d := by
  induction d with
  | zero => simp [agree]
  | succ d ih =>
    rw [pow_succ 2,mul_two,sum_range_add,←sum_add_distrib,pow_succ' 1025]
    apply le_trans _ (Nat.mul_le_mul_left _ ih)
    rw [mul_sum]
    exact sum_le_sum fun x _ => step f x d

theorem twice (f : ℕ → ℕ) (d : ℕ) :
    ∑ x∈range (2^(d+1)), 1024^agree f x d ≤ 2*1025^d := by
  rw [pow_succ,mul_two,sum_range_add,two_mul]
  apply Nat.add_le_add (mass f d)
  simp_rw [add_comm (2^d) _,same]
  exact mass f d

set_option exponentiation.threshold 1024 in
theorem price {n : ℕ} (a : 2^128≤n) :
    2*1025^base n≤2^(71*height n/1000)*1024^(base n-height n/200) := by
  have h := (StripPoolRates.room a).1
  have y := Nat.le_self_pow (by decide : 6≠0) (n+1)
  have b : (1025:ℕ)^512 ≤ 2^5121 := by decide +kernel
  have c : 1025^base n≤2^(5121*(base n/512+1)) := by
    apply (Nat.pow_le_pow_right (by decide : 0<1025) (by omega : base n≤512*(base n/512+1))).trans
    rw [pow_mul,pow_mul];exact Nat.pow_le_pow_left b _
  apply (Nat.mul_le_mul_left 2 c).trans
  rw [←pow_succ',show (1024:ℕ)=2^10 by decide,←pow_mul,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold base height at *;omega)
theorem few {n : ℕ} (a : 2^128≤n) (S : Finset ℕ) (X f : ℕ → ℕ) (inj : Set.InjOn X S)
    (h : ∀ i∈S,X i<2^(base n+1)) (v : ∀ i∈S,base n≤agree f (X i) (base n)+height n/200) :
    S.card≤2^(71*height n/1000) := by
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0<1024^(base n-height n/200))
  apply le_trans _ (price a)
  apply le_trans _ (twice f (base n))
  rw [←smul_eq_mul,←sum_const]
  apply le_trans (b:=∑ i∈S,1024^agree f (X i) (base n))
  · exact sum_le_sum fun i I => Nat.pow_le_pow_right (by decide) (Nat.sub_le_iff_le_add.mpr (v i I))
  let w := fun x => 1024^agree f x (base n)
  change (∑ i∈S,w (X i))≤∑ x∈range (2^(base n+1)),w x
  rw [←sum_image inj]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fun i I => mem_range.mpr (h i I)) (fun _ _ _ => Nat.zero_le _)
#print axioms few
end GuardLinkMotionBall
