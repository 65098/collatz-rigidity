import SieveCost
namespace Q2Audit
open Finset
noncomputable section

def small (P x : ℕ) := ∀ p ∈ x.primeFactors, p ≤ P

def tail (M c a P : ℕ) : Finset ℕ := by
  classical
  exact (range M).filter fun i => small P (c+a*i)

def oddPrimes (P : ℕ) := (range (P+1)).filter fun p => p.Prime ∧ 2 < p

def cost (P x : ℕ) : ℝ :=
  ∑ p ∈ oddPrimes P, (x.factorization p : ℝ) * Real.log p

theorem memOdd {p P : ℕ} : p ∈ oddPrimes P ↔ p ≤ P ∧ p.Prime ∧ 2 < p := by
  simp [oddPrimes]

theorem costNonneg (P x : ℕ) : 0 ≤ cost P x := by
  apply sum_nonneg
  intro p h
  have t := (memOdd.mp h).2.1.one_le
  exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast t))

theorem smallCost {P x : ℕ} (o : ¬2 ∣ x) (s : small P x) :
    Real.log x ≤ cost P x := by
  have pos : x ≠ 0 := fun h => o (h.symm ▸ dvd_zero _)
  rw [← logFactors x pos]
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp hp
    have ne : p ≠ 2 := fun h => o (h ▸ d)
    exact memOdd.mpr ⟨s p hp,pr,lt_of_le_of_ne pr.two_le ne.symm⟩
  · intro p hp _
    have t := (memOdd.mp hp).2.1.one_le
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast t))

theorem facLog {P : ℕ} (_hP : 0 < P) :
    cost P P.factorial ≤ P * Real.log P := by
  have hf := Nat.factorial_pos P
  have hc : cost P P.factorial ≤ Real.log P.factorial := by
    rw [← logFactors _ hf.ne']
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨l,pr,_⟩ := memOdd.mp hp
      exact Nat.mem_primeFactors.mpr ⟨pr,Nat.dvd_factorial pr.pos l,hf.ne'⟩
    · intro p hp _
      have t := (Nat.mem_primeFactors.mp hp).1.one_le
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast t))
  apply hc.trans
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le_pow P)

theorem primeCost {P M c a p X : ℕ} (pr : p.Prime) (cop : p.Coprime a)
    (le : p ≤ P) (pos : 0 < c) (Xpos : 0 < X) (bound : ∀ i < M, c+a*i ≤ X) :
    (P:ℝ) * (∑ i ∈ range M, ((c+a*i).factorization p : ℝ) * Real.log p) ≤
    4 * M * ((P.factorial.factorization p : ℝ) * Real.log p) + P * Real.log X := by
  have lg : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast pr.one_le)
  have e : (Nat.log p X : ℝ) * Real.log p ≤ Real.log X := by
    rw [← Real.log_pow]
    have := pr.pos
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self p Xpos.ne')
  have n : P * ∑ i ∈ range M, (c+a*i).factorization p ≤
      4*M*P.factorial.factorization p + P * Nat.log p X := by
    apply (Nat.mul_le_mul_left P (rowVal pr cop pos bound)).trans
    rw [mul_add]
    exact Nat.add_le_add_right (valuationBudget pr le) _
  have nr := Nat.cast_le (α:=ℝ) |>.mpr n
  push_cast at nr
  rw [← sum_mul,← mul_assoc]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right nr lg
    _ = 4 * M * ((P.factorial.factorization p : ℝ) * Real.log p) +
        P * ((Nat.log p X : ℝ)*Real.log p) := by ring
    _ ≤ _ := by gcongr

theorem costBound {P M c E X : ℕ} (hP : 0 < P)
    (pos : 0 < c) (Xpos : 0 < X) (bound : ∀ i < M, c+2^E*i ≤ X) :
    (∑ i ∈ range M, cost P (c+2^E*i)) ≤
      4 * M * Real.log P + (P+1:ℝ) * Real.log X := by
  have ppos : (0:ℝ) < P := by exact_mod_cast hP
  apply le_of_mul_le_mul_left _ ppos
  unfold cost
  rw [sum_comm,mul_sum]
  calc
    _ ≤ ∑ p ∈ oddPrimes P, (4 * (M:ℝ) * ((P.factorial.factorization p : ℝ) * Real.log p)
        + P * Real.log X) := by
      refine sum_le_sum fun p hp => ?_
      obtain ⟨l,pr,h⟩ := memOdd.mp hp
      have co : p.Coprime 2 := pr.coprime_iff_not_dvd.mpr
        (fun d => (Nat.not_le_of_lt h) (Nat.le_of_dvd (by decide) d))
      exact primeCost pr (co.pow_right E) l pos Xpos bound
    _ = 4 * (M:ℝ) * cost P P.factorial + (oddPrimes P).card * ((P:ℝ) * Real.log X) := by
      rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]; rfl
    _ ≤ 4 * (M:ℝ) * (P * Real.log P) + ((P:ℝ)+1) * (P * Real.log X) := by
      have lg : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast Xpos)
      have hc : (oddPrimes P).card ≤ P+1 := by
        simpa only [card_range] using card_filter_le (range (P+1)) (fun p => p.Prime ∧ 2 < p)
      have h := facLog hP
      gcongr
      exact_mod_cast hc
    _ = _ := by ring

theorem smoothBound {P M c E X : ℕ} {L : ℝ} (hP : 0 < P)
    (pos : 0 < c) (Xpos : 0 < X) (bound : ∀ i < M, c+2^E*i ≤ X)
    (odd : ∀ i < M, ¬ 2 ∣ c+2^E*i) (lo : ∀ i < M, L ≤ Real.log (c+2^E*i : ℕ)) :
    ((tail M c (2^E) P).card:ℝ) * L ≤
      4 * M * Real.log P + (P+1:ℝ) * Real.log X := by
  classical
  refine le_trans ?_ (costBound hP pos Xpos bound)
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s:=tail M c (2^E) P)
    (filter_subset _ _) (fun i _ _ => costNonneg _ _))
  refine sum_le_sum fun i hi => ?_
  obtain ⟨m,s⟩ := mem_filter.mp hi
  exact (lo i (mem_range.mp m)).trans (smallCost (odd i (mem_range.mp m)) s)
end
end Q2Audit
#print axioms Q2Audit.smoothBound
