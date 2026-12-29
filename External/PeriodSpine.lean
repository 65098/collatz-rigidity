import PeriodSurvival
import Q1Retention

/-! Actual Syracuse iterates carry their initial mass at every odd clock. -/
namespace PeriodSpine
open CrossScale Q1Retention PeriodMoment Finset
noncomputable section

theorem strip (n x : ℕ) : v n x ≤ v n (oddPart x) ∧ oddPart x ≤ x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [oddPart]
    split
    · next h =>
        have a := ih (x/2) (by omega)
        have b := PeriodPath.even n (x/2)
        rw [show 2*(x/2)=x by omega] at b
        exact ⟨b.trans a.1,a.2.trans (by omega)⟩
    · exact ⟨le_rfl,le_rfl⟩

theorem oddIter {x : ℕ} (p : 0<x) (a : x%2=1) (n : ℕ) : S^[n] x % 2 = 1 := by
  cases n with
  | zero => exact a
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact (description _ (tpos _ (orbitPos x p n))).2.1

theorem height (x n : ℕ) : S^[n] x ≤ 2^n*x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    apply (strip 0 (T (S^[n] x))).2.trans
    unfold T
    split <;> omega

theorem inside {x n : ℕ} (p : 0<x) (a : x%2=1) (h : x ≤ n) :
    S^[n] x ∈ period n := by
  have b (m : ℕ) : 2^m*(m+1) ≤ 2*3^m := by
    induction m with
    | zero => decide
    | succ m ih =>
      cases m with
      | zero => decide
      | succ m =>
        rw [pow_succ (2:ℕ) (m+1),pow_succ (3:ℕ) (m+1)]
        nlinarith [Nat.two_pow_pos (m+1)]
  exact mem_period.mpr ⟨orbitPos x p n,
    (height x n).trans_lt ((Nat.mul_lt_mul_of_pos_left (by omega : x<n+1)
      (Nat.two_pow_pos n)).trans_le (b n)),oddIter p a n⟩

theorem one {x : ℕ} (a : x%2=1) (n : ℕ) :
    w x * v n x ≤ v (n+1) (S x) := by
  have b := PeriodPath.move n x
  rw [a,Q1PortBudget.stepWeight,if_neg (by omega)] at b
  have e : w x = 3*(x:ℝ)/(3*x+1) := by
    unfold w
    field_simp
    ring
  rw [e]
  exact b.trans (strip _ _).1

theorem push {x : ℕ} (p : 0<x) (a : x%2=1) (n j : ℕ) :
    weight x j * v n x ≤ v (n+j) (S^[j] x) := by
  induction j with
  | zero => simp [weight]
  | succ j ih =>
    rw [weight,prod_range_succ, mul_comm _ (w _),mul_assoc, Function.iterate_succ_apply',
      ← Nat.add_assoc]
    have z := (Real.exp_pos _).le.trans (low_one _ (orbitPos x p j))
    exact (mul_le_mul_of_nonneg_left ih z).trans (one (oddIter p a j) _)

theorem floorMass {x : ℕ} (p : 0<x) (a : x%2=1) (h : Function.Injective (run x))
    (j : ℕ) : Real.exp (-Q1SparseRun.cost 0/3) / x ≤ v j (S^[j] x) := by
  have b := push p a 0 j
  rw [Nat.zero_add, v, PeriodPath.init, mul_one_div] at b
  exact (div_le_div_of_nonneg_right (retained p j 0 (inj p h).injOn
    (fun _ _ => Nat.zero_le _)) (by positivity)).trans b

#print axioms inside
#print axioms push
#print axioms floorMass
end
end PeriodSpine
