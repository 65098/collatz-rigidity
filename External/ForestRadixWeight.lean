import ForestRadixLift
namespace ForestRadixWeight
open ForestRadixLift Finset
def misses (A : Finset ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, x => misses A f k (x%3^k) + if (kids A f k (x%3^k)).card=3 then 0 else 1
def cost (k m : ℕ) := 3^m*2^(k-m)
variable (A : Finset ℕ) (f : ℕ → ℕ)

theorem le (k x : ℕ) : misses A f k x≤k := by
  induction k generalizing x with
  | zero => simp [misses]
  | succ k ih =>
    rw [misses]
    have := ih (x%3^k)
    split <;> omega

theorem mono {k m j : ℕ} (l : m≤j) (h : j≤k) : cost k m≤cost k j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  unfold cost
  rw [show k-m=d+(k-(m+d)) by omega,pow_add 2,pow_add 3,←mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) d))

theorem block (k r : ℕ) :
    (∑ x∈kids A f k r,cost (k+1) (misses A f (k+1) x)) ≤ 6*cost k (misses A f k r) := by
  have h := le A f k r
  have c := cap A f k r
  by_cases g : (kids A f k r).card=3
  · have eq (x) (X : x∈kids A f k r) :
        cost (k+1) (misses A f (k+1) x)=2*cost k (misses A f k r) := by
      rw [misses,(mem_filter.mp X).2,if_pos g,add_zero,cost,cost,
        show k+1-misses A f k r=k-misses A f k r+1 by omega,pow_succ];ring
    rw [sum_congr rfl eq,sum_const,g,smul_eq_mul];omega
  have eq (x) (X : x∈kids A f k r) :
      cost (k+1) (misses A f (k+1) x)=3*cost k (misses A f k r) := by
    rw [misses,(mem_filter.mp X).2,if_neg g,cost,cost,pow_succ,Nat.add_sub_add_right];ring
  rw [sum_congr rfl eq,sum_const,smul_eq_mul]
  exact (Nat.mul_le_mul_right _ (show (kids A f k r).card≤2 by omega)).trans (by omega)

theorem mass (k : ℕ) : (∑ x∈levels A f k,cost k (misses A f k x)) ≤ 2^k*3^k := by
  induction k with
  | zero =>
    have h : levels A f 0⊆{0} := by
      intro x X
      obtain ⟨i,_,rfl⟩ := mem_image.mp X
      simp;omega
    apply (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)).trans
    simp [misses,cost]
  | succ k ih =>
    apply (sum_le_sum_of_subset_of_nonneg (cover A f k) (fun _ _ _ => Nat.zero_le _)).trans
    rw [sum_biUnion (by
      intro i _ j _ ne
      exact disjoint_left.mpr fun _ I J => ne ((mem_filter.mp I).2.symm.trans (mem_filter.mp J).2))]
    apply (sum_le_sum fun r _ => block A f k r).trans
    rw [←mul_sum,pow_succ,pow_succ]
    exact (Nat.mul_le_mul_left 6 ih).trans (by apply le_of_eq;ring)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestRadixWeight.le, #[`ForestRadixWeight.misses]),
      (`ForestRadixWeight.mono, #[`Nat.pow_le_pow_left]),
      (`ForestRadixWeight.block, #[`ForestRadixWeight.le,`ForestRadixLift.cap]),
      (`ForestRadixWeight.mass, #[`ForestRadixWeight.block,`ForestRadixLift.cover,`Finset.sum_biUnion])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestRadixWeight
