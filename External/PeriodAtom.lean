import PeriodFlow

/-! A two-step bound on the largest Syracuse atom. -/
namespace PeriodAtom
open Finset CrossScale SyracuseBalance StreamEdge PeriodMoment
noncomputable section

def branch (n y : ℕ) : ℝ :=
  ∑ x ∈ period n, if (T x : Z (n+1)) = (y : Z (n+1)) then rho n x else 0

theorem step (n y : ℕ) :
    2 * rho (n+1) y = rho (n+1) (2*y) + 3 * branch n y := by
  have e := balance n (y : Z (n+1))
  rw [← PeriodResidue.sum_period n] at e
  have b : branch n y = (3:ℝ)^n *
      ∑ x ∈ period n, if Erdos1135.Tao.syracStep n (x : Z n) 1 = (y : Z (n+1))
        then P n x else 0 := by
    rw [branch, mul_sum]
    apply sum_congr rfl
    intro x h
    rw [SyracusePair.up n x (mem_period.mp h).2.2]
    split <;> simp [rho]
  rw [b, rho, rho, Nat.cast_mul, Nat.cast_ofNat, pow_succ' (3:ℝ)]
  linarith only [congrArg (fun r : ℝ => 3 * 3^n * r) e]

theorem no_branch (n y : ℕ) (h : y % 3 ≠ 2) : branch n y = 0 := by
  apply sum_eq_zero
  intro x hx
  apply if_neg
  intro e
  have eq : T x % 3 = y % 3 :=
    Nat.ModEq.of_dvd (dvd_pow_self 3 (Nat.succ_ne_zero n))
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp e)
  have o := (mem_period.mp hx).2.2
  have b : 2 * T x = 3*x + 1 := by unfold T; split <;> omega
  omega

theorem branch_bound {n : ℕ} (h : ∀ x, rho n x ≤ (2:ℝ)^n) (y : ℕ) :
    branch n y ≤ (2:ℝ)^n := by
  unfold branch
  by_cases u : ∃ x ∈ period n, (T x : Z (n+1)) = (y : Z (n+1))
  · obtain ⟨x,hx,ex⟩ := u
    rw [sum_eq_single_of_mem x hx, if_pos ex]
    · exact h x
    intro z hz ne
    apply if_neg
    intro ez
    have q : T z = T x := (PeriodFlow.cast_iff hz (PeriodFlow.target hx)).mp
      ((SyracusePair.up n z (mem_period.mp hz).2.2).symm.trans (ez.trans ex.symm))
    have a := (mem_period.mp hx).2.2
    have b := (mem_period.mp hz).2.2
    unfold T at q
    split at q <;> split at q <;> omega
  push Not at u
  rw [sum_eq_zero (fun x hx => if_neg (u x hx))]
  positivity

theorem pair {n : ℕ} (h : ∀ x, rho n x ≤ (2:ℝ)^n) (y : ℕ) :
    4 * rho (n+1) y ≤ rho (n+1) (2*(2*y)) + 6 * (2:ℝ)^n := by
  by_cases p : y % 3 = 2
  · have z := no_branch n (2*y) (by omega)
    linarith only [z, step n y, step n (2*y), branch_bound h y]
  have z := no_branch n y p
  have a : (0:ℝ) ≤ 2^n := by positivity
  linarith only [z, a, step n y, step n (2*y), branch_bound h (2*y)]

theorem bound (n x : ℕ) : rho n x ≤ (2:ℝ)^n := by
  induction n generalizing x with
  | zero => simpa using ceiling 0 x
  | succ n ih =>
    obtain ⟨y,_,m⟩ := exists_max_image (period (n+1)) (rho (n+1))
      ⟨_,PeriodResidue.rep_mem (0 : Z (n+1))⟩
    have top (z : ℕ) : rho (n+1) z ≤ rho (n+1) y := by
      have t := m _ (PeriodResidue.rep_mem (z : Z (n+1)))
      rwa [rho, PeriodResidue.cast_rep] at t
    apply (top x).trans
    rw [pow_succ (2:ℝ)]
    linarith only [pair ih y, top (2*(2*y))]

theorem outer_energy (n : ℕ) :
    (∑ y ∈ Ioc (3^n) (2*3^n), (v n y)^2) ≤ (2/3:ℝ)^n := by
  have u : PeriodFlow.outer n ≤ 1 :=
    PeriodResidue.interval _ _ (fun _ a => mem_Ioc.mp a)
  calc
    _ ≤ (2/3:ℝ)^n * PeriodFlow.outer n := by
      rw [PeriodFlow.outer, mul_sum]
      apply sum_le_sum
      intro y hy
      have a : (3:ℝ)^n < y := by exact_mod_cast (mem_Ioc.mp hy).1
      rw [pow_two]
      apply mul_le_mul_of_nonneg_right _ (v_nonneg n y)
      rw [v, div_pow]
      exact div_le_div₀ (by positivity) (bound n y) (by positivity) a.le
    _ ≤ _ := mul_le_of_le_one_right (by positivity) u

#print axioms step
#print axioms no_branch
#print axioms branch_bound
#print axioms pair
#print axioms bound
#print axioms outer_energy
end
end PeriodAtom
