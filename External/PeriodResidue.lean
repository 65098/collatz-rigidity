import PeriodMoment

/-! Positive odd representatives of the residue classes modulo a power of three. -/
namespace PeriodResidue
open Finset PeriodMoment SyracuseBalance Erdos1135.Tao
noncomputable section

def rep {n : ℕ} (z : Z n) : ℕ :=
  if z.val % 2 = 1 then z.val else z.val + 3^n

theorem rep_mem {n : ℕ} (z : Z n) : rep z ∈ period n := by
  have h := ZMod.val_lt z
  have e : 3^n % 2 = 1 := by rw [Nat.pow_mod]; simp
  rw [mem_period, rep]
  split <;> omega

theorem cast_rep {n : ℕ} (z : Z n) : (rep z : Z n) = z := by
  unfold rep
  split
  · exact ZMod.natCast_zmod_val z
  · rw [Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]

theorem rep_cast {n x : ℕ} (h : x ∈ period n) : rep (x : Z n) = x := by
  obtain ⟨_, hi, hx⟩ := mem_period.mp h
  have e : 3^n % 2 = 1 := by rw [Nat.pow_mod]; simp
  rw [rep, ZMod.val_natCast]
  by_cases l : x < 3^n
  · rw [Nat.mod_eq_of_lt l, if_pos hx]
  rw [Nat.mod_eq_sub_mod (le_of_not_gt l), Nat.mod_eq_of_lt (show x - 3^n < 3^n by omega)]
  split <;> omega

def periodEquiv (n : ℕ) : ↥(period n) ≃ Z n where
  toFun x := (x.val : Z n)
  invFun z := ⟨rep z, rep_mem z⟩
  left_inv x := Subtype.ext (rep_cast x.property)
  right_inv z := cast_rep z

theorem sum_period (n : ℕ) (f : Z n → ℝ) :
    (∑ x ∈ period n, f x) = ∑ z, f z := by
  apply sum_bij' (fun (x : ℕ) _ => (x : Z n)) (fun z _ => rep z)
  · intros; exact mem_univ _
  · intros; exact rep_mem _
  · intro x hx; exact rep_cast hx
  · intro z _; exact cast_rep z
  · intros; rfl

theorem probability (n : ℕ) : ∑ z : Z n, P n z = 1 := by
  unfold P syracPMFMassVector
  rw [← ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]
  have e := PMF.tsum_coe (syracPMF n)
  rw [tsum_fintype] at e
  rw [e]
  simp

theorem total (n : ℕ) : (∑ x ∈ period n, StreamEdge.rho n x) = (3:ℝ)^n := by
  unfold StreamEdge.rho
  rw [← mul_sum, sum_period n (P n), probability, mul_one]

theorem interval_inj (n : ℕ) (S : Finset ℕ)
    (h : ∀ x ∈ S, 3^n < x ∧ x ≤ 2*3^n) :
    Set.InjOn (fun x : ℕ => (x : Z n)) ↑S := by
  intro x hx y hy eq
  obtain ⟨x₀,x₁⟩ := h x hx
  obtain ⟨y₀,y₁⟩ := h y hy
  have p : ((x - (3^n + 1) : ℕ) : Z n) = ((y - (3^n + 1) : ℕ) : Z n) := by
    rw [Nat.cast_sub x₀, Nat.cast_sub y₀, show (x : Z n) = (y : Z n) from eq]
  have q := congrArg ZMod.val p
  rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (show x - (3^n + 1) < 3^n by omega),
      Nat.mod_eq_of_lt (show y - (3^n + 1) < 3^n by omega)] at q
  omega

theorem interval (n : ℕ) (S : Finset ℕ)
    (h : ∀ x ∈ S, 3^n < x ∧ x ≤ 2*3^n) :
    (∑ x ∈ S, PeriodMoment.v n x) ≤ 1 := by
  calc
    _ ≤ ∑ x ∈ S, P n x := by
      apply sum_le_sum
      intro x hx
      have a : (3:ℝ)^n < x := by exact_mod_cast (h x hx).1
      rw [v, StreamEdge.rho, div_le_iff₀ (lt_trans (by positivity) a), mul_comm (P n x)]
      exact mul_le_mul_of_nonneg_right a.le ENNReal.toReal_nonneg
    _ = ∑ z ∈ S.image (fun x : ℕ => (x : Z n)), P n z :=
      (sum_image (f := P n) (interval_inj n S h)).symm
    _ ≤ ∑ z : Z n, P n z :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => ENNReal.toReal_nonneg)
    _ = 1 := probability n

/-- A complete upper half-period contributes at most one to the second moment. -/
theorem interval_energy (n : ℕ) (S : Finset ℕ)
    (h : ∀ x ∈ S, 3^n < x ∧ x ≤ 2*3^n) :
    (∑ x ∈ S, (PeriodMoment.v n x)^2) ≤ 1 := by
  apply le_trans _ (interval n S h)
  apply sum_le_sum
  intro x hx
  have le : v n x ≤ 1 := (single_le_sum (f := v n)
    (fun y _ => v_nonneg n y) hx).trans (interval n S h)
  rw [pow_two]
  exact mul_le_of_le_one_right (v_nonneg n x) le

#print axioms periodEquiv
#print axioms sum_period
#print axioms total
#print axioms interval
#print axioms interval_energy
end
end PeriodResidue
