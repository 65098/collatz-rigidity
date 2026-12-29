import PeriodSpine
import PeriodTail

/-! From mass at a fixed integer across time to mass in one finite period. -/
namespace PeriodPropagation
open CrossScale Q1Retention PeriodMoment PeriodSpine Finset Filter
noncomputable section

def path (x n : ℕ) := (range n).image fun i => S^[n-i] x
def saved : ℝ := Real.exp (-Q1SparseRun.cost 0/3)

theorem saved_pos : 0 < saved := Real.exp_pos _

theorem sub {x n : ℕ} (p : 0<x) (a : x%2=1) (h : x ≤ n) :
    path x n ⊆ period n := by
  intro y u
  obtain ⟨i,_,rfl⟩ := mem_image.mp u
  have b : 2^n*x < 2*3^n := by
    have d (m : ℕ) : 2^m*(m+1) ≤ 2*3^m := by
      induction m with
      | zero => decide
      | succ m ih =>
        cases m with
        | zero => decide
        | succ m =>
          rw [pow_succ (2:ℕ) (m+1),pow_succ (3:ℕ) (m+1)]
          nlinarith [Nat.two_pow_pos (m+1)]
    exact (Nat.mul_lt_mul_of_pos_left (by omega : x<n+1) (Nat.two_pow_pos n)).trans_le (d n)
  exact mem_period.mpr ⟨orbitPos x p _, (height x _).trans_lt
    ((Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le n i))).trans_lt b),
    oddIter p a _⟩

theorem sum {x : ℕ} (p : 0<x) (a : x%2=1) (h : Function.Injective (run x)) (n : ℕ) :
    saved * (∑ i ∈ range n, v i x) ≤ ∑ y ∈ path x n, v n y := by
  have u : Set.InjOn (fun i => S^[n-i] x) (range n : Set ℕ) := by
    intro i b j c e
    have t := inj p h e
    have := mem_range.mp b
    have := mem_range.mp c
    omega
  rw [path,sum_image u,mul_sum]
  apply sum_le_sum
  intro i b
  have f := push p a i (n-i)
  rw [Nat.add_sub_of_le (mem_range.mp b).le] at f
  exact (mul_le_mul_of_nonneg_right (retained p _ 0 (inj p h).injOn
    (fun _ _ => Nat.zero_le _)) (v_nonneg i x)).trans f

theorem necessary {x : ℕ} (p : 0<x) (a : x%2=1) (h : Function.Injective (run x))
    {n : ℕ} (r : x≤n) {e : ℝ} (s : PeriodTail.small n (saved*e)) :
    (∑ i ∈ range n, v i x) < e*n := by
  apply lt_of_mul_lt_mul_left _ saved_pos.le
  rw [← mul_assoc]
  exact (sum p a h n).trans_lt (s _ (sub p a r) (card_image_le.trans (card_range n).le))

#print axioms sub
#print axioms sum
#print axioms necessary
end
end PeriodPropagation
