import FuseSchedule
namespace FuseMass
open Finset Classical FuseFamily ResidueImage ResidueHarmonic
noncomputable section
variable {n k D C M Q m s : ℕ} {J : ℕ → ℕ}

theorem dropped (F : Tags) (v : k ≤ s) (U : Finset ℕ)
    (h : ∀ y ∈ U, 3^s ≤ 2*y ∧ y < 3^s) :
    ∑ y ∈ U, gap F k y * (1/(y:ℝ)) ≤ 4*rate F k := by
  have r : U ⊆ range (3^s) := fun y Y => mem_range.mpr (h y Y).2
  have f (y) : 0 ≤ gap F k y := by unfold gap;split <;> norm_num
  have t := (sum_le_sum_of_subset_of_nonneg (f:=gap F k) r (fun y _ _ => f y)).trans
    (longShell F v)
  have a (y) (Y : y ∈ U) : gap F k y * (1/(y:ℝ)) ≤ gap F k y * (2/(3:ℝ)^s) := by
    apply mul_le_mul_of_nonneg_left _ (f y)
    have l := (h y Y).1
    have p : 0 < 3^s := by positivity
    have z : 0 < y := by omega
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast l
  apply (sum_le_sum a).trans
  rw [←sum_mul]
  apply (mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ 2/(3:ℝ)^s)).trans
  exact le_of_eq (by field_simp;ring)

def retain (F : Tags) (n k D C : ℕ) (J : ℕ → ℕ) (M Q m : ℕ) :=
  (pool n k D C J M Q m).filter (together F k)

def remaining (F : Tags) (n k D C : ℕ) (J : ℕ → ℕ) (M Q m : ℕ) : ℝ :=
  ∑ y ∈ retain F n k D C J M Q m, 1/(y:ℝ)

theorem upper (F : Tags) (d : k*k+k ≤ n) (u : M ≤ k) :
    mass n k D C J M Q m ≤ remaining F n k D C J M Q m +
      4*(2*M+2)*((k:ℝ)+1)*rate F k := by
  let Y := pool n k D C J M Q m
  have g : ∑ y ∈ Y, gap F k y*(1/(y:ℝ)) ≤ 4*(2*M+2)*((k:ℝ)+1)*rate F k := by
    unfold Y pool
    rw [sum_biUnion (separated d u)]
    have l (s : ℕ) (S : s ∈ ResidueBand.band n k M) :
        ∑ y ∈ block n k D C J Q m s, gap F k y*(1/(y:ℝ)) ≤ 4*rate F k := by
      apply dropped F (show k ≤ s by have w := ResidueDecode.large d u S;omega)
      intro y a
      have f := interval d u S a
      exact ⟨f.1,f.2.1⟩
    apply (sum_le_sum l).trans
    rw [sum_const,nsmul_eq_mul]
    have w : ((ResidueBand.band n k M).card:ℝ) ≤ (2*M+2)*((k:ℝ)+1) :=
      by exact_mod_cast ResidueBand.width n k M
    linarith only [mul_le_mul_of_nonneg_right w (nonneg F k)]
  apply le_trans _ (add_le_add le_rfl g)
  unfold remaining retain mass Y
  rw [sum_filter,←sum_add_distrib]
  apply sum_le_sum
  intro y _
  by_cases h : together F k y <;> simp [gap,h]

#print axioms upper
end
end FuseMass
