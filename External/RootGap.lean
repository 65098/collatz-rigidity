import RootMix
import CapVirtual

/-! Square-root decay along the nonempty prefixes pays for the total
affine displacement and the next ternary precision. -/
namespace RootGap
open Finset UnitWord RootMix
noncomputable section

theorem geom (n : ℕ) :
    (∑ k ∈ range n, (2*(k:ℝ)+1)/3^k) + (3*(n:ℝ)+3)/3^n = 3 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ,add_assoc,Nat.cast_succ,pow_succ]
    exact (congrArg (_ + ·) (by ring :
      (2*(n:ℝ)+1)/3^n + (3*((n:ℝ)+1)+3)/(3^n*3) = (3*(n:ℝ)+3)/3^n)).trans ih

theorem cost (n : ℕ) : (∑ j ∈ range n, (1:ℝ)/3^(j+1).sqrt) ≤ 3 := by
  have h : ∀ j ∈ range n, (j+1).sqrt ∈ range (n+1) := by
    intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.sqrt_le_self _).trans (mem_range.mp hj)))
  rw [←sum_fiberwise_of_maps_to (g:=fun j => (j+1).sqrt) h]
  refine le_trans ?_ ((le_add_of_nonneg_right (by positivity :
    (0:ℝ) ≤ (3*(↑(n+1:ℕ):ℝ)+3)/3^(n+1))).trans_eq (geom (n+1)))
  apply sum_le_sum
  intro k _
  let T := (range n).filter fun j => (j+1).sqrt = k
  have t : T.card ≤ 2*k+1 := by
    have s : T.image Nat.succ ⊆ Ico (k*k) ((k+1)*(k+1)) := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      have e : (j+1).sqrt=k := (mem_filter.mp hj).2
      rw [←e]
      exact mem_Ico.mpr ⟨Nat.sqrt_le _,Nat.lt_succ_sqrt _⟩
    have v := card_le_card s
    rw [card_image_of_injective _ Nat.succ_injective,Nat.card_Ico] at v
    rw [show (k+1)*(k+1)=k*k+(2*k+1) by ring,Nat.add_sub_cancel_left] at v
    exact v
  calc
    _ = ∑ _j ∈ T, (1:ℝ)/3^k := sum_congr rfl (fun j hj => by rw [(mem_filter.mp hj).2])
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_one_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast t) (by positivity)

variable {w : List ℕ} {y : ℕ} {D : ℝ}

theorem gapSum (h : legal y w) :
    (y:ℝ)-factor w.length w.sum * endpoint y w =
      (∑ j ∈ range w.length, factor (j+1) (w.take (j+1)).sum)/3 := by
  induction w using List.reverseRecOn with
  | nil => simp [factor,endpoint,Competition.WordClock.decode]
  | append_singleton w a ih =>
    obtain ⟨u,d⟩ := step h
    have z : (2:ℝ)^a * endpoint y w = 3 * (endpoint y (w ++ [a]) : ℝ) + 1 :=
      by exact_mod_cast d
    have c : (∑ j ∈ range w.length, factor (j+1) ((w ++ [a]).take (j+1)).sum) =
        ∑ j ∈ range w.length, factor (j+1) (w.take (j+1)).sum := by
      apply sum_congr rfl
      intro j hj
      rw [List.take_append_of_le_length (mem_range.mp hj)]
    rw [List.length_append,List.length_singleton,sum_range_succ,c,
      List.take_of_length_le (by simp),add_div,←ih u,List.sum_append,List.sum_singleton]
    unfold factor
    rw [pow_succ,pow_add]
    field_simp
    linear_combination (3:ℝ)^w.length * z

theorem partialLegal (h : legal y w) (j : ℕ) : legal y (w.take j) := by
  induction w using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton w a ih =>
    by_cases t : j ≤ w.length
    · rw [List.take_append_of_le_length t]
      exact ih (step h).1
    rw [List.take_of_length_le (by simp;omega)]
    exact h

def decay (D : ℝ) (w : List ℕ) :=
  ∀ j : ℕ, 0<j → j≤w.length → factor j (w.take j).sum ≤ D/3^j.sqrt

theorem control (p : 0≤D) (h : legal y w) (a : decay D w)
    (j : ℕ) (l : 0<j) (r : j≤w.length) : good y j (9*D) (w.take j) := by
  have e := gapSum (partialLegal h j)
  rw [List.length_take_of_le r] at e
  unfold good
  rw [e]
  refine ⟨div_nonneg (sum_nonneg fun _ _ => (factor_pos ..).le) (by norm_num),?_,?_⟩
  · have t : (∑ i ∈ range j, factor (i+1) ((w.take j).take (i+1)).sum) ≤ D*3 := by
      apply le_trans _ (mul_le_mul_of_nonneg_left (cost j) p)
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      have s : i+1 ≤ j := mem_range.mp hi
      rw [List.take_take,min_eq_left s,mul_one_div]
      exact a _ (by omega) (s.trans r)
    linarith only [t,p]
  · have v : 1+k (j+1) ≤ j.sqrt+2 := by
      unfold k
      have : (j+1).sqrt ≤ j.sqrt+1 := Nat.sqrt_succ_le_succ_sqrt j
      omega
    apply le_trans (mul_le_mul (a j l r) (pow_le_pow_right₀ (by norm_num) v)
      (by positivity) (by positivity))
    rw [pow_add,←mul_assoc,div_mul_cancel₀ _ (by positivity)]
    exact le_of_eq (by ring)

theorem from_position (p : 0<D) (t : 0<y) (h : legal y w)
    (a : ∀ j : ℕ, 0<j → j≤w.length →
      (y:ℝ)*3^j.sqrt/D ≤ endpoint y (w.take j)) : decay D w := by
  intro j l r
  have e := gapSum (partialLegal h j)
  rw [List.length_take_of_le r] at e
  have g := sub_nonneg.mp (e.ge.trans' (div_nonneg
    (sum_nonneg fun _ _ => (factor_pos ..).le) (by norm_num)))
  have v := (mul_le_mul_of_nonneg_left (a j l r) (factor_pos ..).le).trans g
  rw [←mul_div_assoc,div_le_iff₀ p] at v
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by exact_mod_cast t : (0:ℝ)<y)
  exact le_trans (by apply le_of_eq; ring) v

theorem positions {A : Finset (List ℕ)} {n : ℕ} (p : 0<D) (t : 0<y)
    (a : ∀ w ∈ A, legal y w ∧ w.length=n ∧ ∀ j : ℕ, 0<j → j≤n →
      (y:ℝ)*3^j.sqrt/D ≤ endpoint y (w.take j)) : RootMix.admissible y n (9*D) A := by
  intro w hw
  obtain ⟨h,l,g⟩ := a w hw
  have r := from_position p t h (by rw [l]; exact g)
  exact ⟨l,CapVirtual.positive h,fun j hj u _ => control p.le h r j (by omega) (by omega)⟩

#print axioms positions
#print axioms control
#print axioms from_position
#print axioms gapSum
#print axioms cost
end
end RootGap
