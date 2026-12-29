import SyracuseOccupation
import PeriodResidue

/-! Finite bounds for the occupation of small representatives at positive odd depth. -/
namespace PeriodSite
open Finset Clock24 CrossScale SyracuseBalance SyracusePair SyracuseOccupation
noncomputable section

theorem endpoint {v t : ℕ} (h : v < 2^t) : run v t < 3^odds v t := by
  induction t generalizing v with
  | zero =>
    rw [pow_zero] at h
    simpa [odds,run] using h
  | succ t ih =>
    rw [pow_succ] at h
    have u : run v t < 2 * 3^odds v t := by
      by_cases a : v < 2^t
      · have := ih a
        omega
      let b := v - 2^t
      have e : v = b + 2^t := by unfold b; omega
      have f := ih (v := b) (by unfold b; omega)
      have w := DeepFork.shadow b 1 t
      rw [mul_one,mul_one] at w
      rw [e,w.1,w.2]
      omega
    rw [run,odds]
    by_cases e : run v t % 2 = 0
    · rw [e,add_zero]
      unfold T
      split <;> omega
    rw [show run v t % 2 = 1 by omega,pow_succ]
    unfold T
    split <;> omega

theorem zero (t : ℕ) : run 0 t = 0 ∧ odds 0 t = 0 := by
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih => simp [run, odds, ih.1, ih.2, T]

theorem support {t n y v : ℕ} (p : 0 < n) (a : v < 2^t)
    (b : odds v t = n) (e : (run v t : Z n) = (y : Z n)) :
    v ∈ Icc 1 ((2^t*y)/3^n) := by
  apply mem_Icc.mpr
  constructor
  · by_contra! q
    rw [show v = 0 by omega, (zero t).2] at b
    omega
  have z : run v t < 3^n := by rw [← b]; exact endpoint a
  have w : run v t % 3^n = y % 3^n := (ZMod.natCast_eq_natCast_iff _ _ _).mp e
  rw [Nat.mod_eq_of_lt z] at w
  have l : run v t ≤ y := w.le.trans (Nat.mod_le _ _)
  have d : 3^odds v t * v ≤ 2^t * run v t := OddCharge.ordered v t
  rw [b, mul_comm (3^n)] at d
  exact (Nat.le_div_iff_mul_le (by positivity : 0 < 3^n)).mpr
    (d.trans (Nat.mul_le_mul_left _ l))

theorem pack (t n Y : ℕ) (p : 0 < n) (A : Finset ℕ)
    (h : ∀ y ∈ A, y ≤ Y) (u : Set.InjOn (fun y : ℕ => (y : Z n)) ↑A) :
    (∑ y ∈ A, law t n y) ≤ (Y:ℝ)/3^n := by
  let I := Icc 1 ((2^t*Y)/3^n)
  have r : I.card * 3^n ≤ 2^t*Y := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < 3^n)).mp
    simp [I,Nat.card_Icc]
  unfold law
  rw [← sum_div, div_le_div_iff₀ (by positivity) (by positivity), mul_comm (Y:ℝ),sum_comm]
  apply le_trans _ (show (I.card:ℝ)*3^n ≤ 2^t*Y by exact_mod_cast r)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∑ v ∈ range (2^t), (if v ∈ I then (1:ℝ) else 0) := by
      apply sum_le_sum
      intro v hv
      by_cases ex : ∃ y ∈ A, odds v t = n ∧ (run v t : Z n) = (y : Z n)
      · obtain ⟨y,hy,b,e⟩ := ex
        have a := mem_Icc.mp (support p (mem_range.mp hv) b e)
        have m : v ∈ I := mem_Icc.mpr
          ⟨a.1,a.2.trans (Nat.div_le_div_right (Nat.mul_le_mul_left _ (h y hy)))⟩
        rw [if_pos m, sum_eq_single_of_mem y hy]
        · simp [hit,b,e]
        intro z hz ne
        apply if_neg
        exact fun q => ne (u hz hy (q.2.symm.trans e))
      push Not at ex
      have q (y : ℕ) (hy : y ∈ A) : hit n y (odds v t) (run v t) = 0 :=
        if_neg (fun d => ex y hy d.1 d.2)
      rw [sum_eq_zero q]
      split <;> simp
    _ ≤ (I.card:ℝ) := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      exact Nat.cast_le.mpr (card_le_card (fun _ a => (mem_filter.mp a).2))

theorem period_sum (t n Y : ℕ) (p : 0 < n) (A : Finset ℕ)
    (a : A ⊆ PeriodMoment.period n) (h : ∀ y ∈ A, y ≤ Y) :
    (∑ y ∈ A, law t n y) ≤ (Y:ℝ)/3^n := by
  apply pack t n Y p A h
  intro x hx z hz e
  exact (PeriodResidue.rep_cast (a hx)).symm.trans
    ((congrArg PeriodResidue.rep e).trans (PeriodResidue.rep_cast (a hz)))

theorem period_prefix (T n Y : ℕ) (p : 0 < n) (A : Finset ℕ)
    (a : A ⊆ PeriodMoment.period n) (h : ∀ y ∈ A, y ≤ Y) :
    (∑ y ∈ A, visits T n y) ≤ T * ((Y:ℝ)/3^n) := by
  unfold visits
  rw [sum_comm]
  apply le_trans (sum_le_sum (s := range T) (fun t _ => period_sum t n Y p A a h))
  rw [sum_const, card_range, nsmul_eq_mul]

theorem site (t n y : ℕ) (p : 0 < n) : law t n y ≤ (y:ℝ)/3^n := by
  simpa using pack t n y p {y} (by simp)
    (by intro x hx z hz _; simp at hx hz; exact hx.trans hz.symm)

theorem «prefix» (T n y : ℕ) (p : 0 < n) : visits T n y ≤ T * ((y:ℝ)/3^n) := by
  unfold visits
  apply le_trans (sum_le_sum (s := range T) (fun t _ => site t n y p))
  rw [sum_const, card_range, nsmul_eq_mul]

#print axioms endpoint
#print axioms support
#print axioms pack
#print axioms period_sum
#print axioms period_prefix
#print axioms site
#print axioms PeriodSite.prefix
end
end PeriodSite
