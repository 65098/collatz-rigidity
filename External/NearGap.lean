import RootGap
import NearMix

/-! A bit of contraction per L odd steps suffices to bound total displacement. -/
namespace NearGap
open Finset UnitWord
noncomputable section

theorem geom (n : ℕ) : (∑ k ∈ range n, (1/2:ℝ)^k) + 2*(1/2:ℝ)^n = 2 := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [sum_range_succ,pow_succ];linarith only [ih]

variable {L n j d q : ℕ}

theorem price (l : 0<L) (a : (factor j d)^L ≤ (1/2:ℝ)^j) :
    factor j d ≤ (1/2:ℝ)^(j/L) := by
  apply le_of_pow_le_pow_left₀ l.ne' (by positivity)
  rw [←pow_mul]
  exact a.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.div_mul_le_self j L))

theorem geometric (l : 0<L) (n : ℕ) :
    (∑ j ∈ range n, (1/2:ℝ)^((j+1)/L)) ≤ (L:ℝ)*2 := by
  have h : ∀ j ∈ range n, (j+1)/L ∈ range (n+1) := by
    intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.div_le_self _ _).trans (mem_range.mp hj)))
  rw [←sum_fiberwise_of_maps_to (g:=fun j => (j+1)/L) h]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_right (by positivity : (0:ℝ) ≤ 2*(1/2:ℝ)^(n+1))).trans_eq
      (geom (n+1))) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro k _
  let T := (range n).filter fun j => (j+1)/L=k
  have a : T.card ≤ L := by
    rw [← card_range L]
    apply card_le_card_of_injOn (fun j => (j+1)%L)
    · intro j _
      exact mem_range.mpr (Nat.mod_lt _ l)
    intro i hi j hj e
    have q := Nat.mod_add_div (i+1) L
    rw [show (i+1)%L=(j+1)%L from e,(mem_filter.mp hi).2,←(mem_filter.mp hj).2,
      Nat.mod_add_div] at q
    omega
  calc
    _ = ∑ _j ∈ T, (1/2:ℝ)^k := sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast a) (by positivity)

theorem precision (l : 0<L) (a : (factor j d)^L ≤ (1/2:ℝ)^j)
    (r : 2*q*L ≤ j) : factor j d * 3^q ≤ 1 := by
  have b := (price l a).trans (pow_le_pow_of_le_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) ((Nat.le_div_iff_mul_le l).mpr r))
  apply le_trans (mul_le_mul_of_nonneg_right b (by positivity))
  rw [pow_mul,←mul_pow]
  exact pow_le_one₀ (by norm_num) (by norm_num)

def decay (L : ℕ) (w : List ℕ) :=
  ∀ j : ℕ, 0<j → j≤w.length → (factor j (w.take j).sum)^L ≤ (1/2:ℝ)^j

theorem control {y : ℕ} {w : List ℕ} (l : 0<L) (a : decay L w)
    (t : 1 ≤ j) (r : j≤w.length) (h : legal y (w.take j)) :
    NearMix.good L y j (3*L) (w.take j) := by
  have e := RootGap.gapSum h
  rw [List.length_take_of_le r] at e
  unfold NearMix.good
  rw [e]
  refine ⟨div_nonneg (sum_nonneg fun _ _ => (factor_pos ..).le) (by norm_num),?_,?_⟩
  · have u : (∑ i ∈ range j, factor (i+1) ((w.take j).take (i+1)).sum) ≤ (L:ℝ)*2 := by
      apply le_trans _ (geometric l j)
      apply sum_le_sum
      intro i hi
      have s : i+1 ≤ j := mem_range.mp hi
      rw [List.take_take,min_eq_left s]
      exact price l (a _ (by omega) (s.trans r))
    linarith only [u,Nat.cast_nonneg (α:=ℝ) L]
  · have b : 2*NearMix.k L (j+1)*L ≤ j := by
      have g := Nat.div_mul_le_self (j+1) (16*L)
      unfold NearMix.k
      nlinarith only [g,t]
    have v := precision l (a j t r) b
    rw [pow_add,pow_one,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (v.trans (by exact_mod_cast l : (1:ℝ) ≤ L)) (by norm_num)

theorem arithmetic :
    (factor j d)^L ≤ (1/2:ℝ)^j ↔ (3^j)^L * 2^j ≤ (2^d)^L := by
  unfold factor
  rw [div_pow,div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  norm_cast

theorem admissible {A : Finset (List ℕ)} (l : 0<L)
    (a : ∀ w ∈ A, w.length=n ∧ (∀ z ∈ w, 0<z) ∧ decay L w) (y : ℕ) :
    NearMix.admissible L y n (3*L) A := by
  intro w hw
  obtain ⟨e,p,d⟩ := a w hw
  exact ⟨e,p,fun _ t r h => control l d t (r.trans_eq e.symm) h⟩

#print axioms arithmetic
#print axioms admissible
#print axioms control
#print axioms geometric
#print axioms price
end
end NearGap
