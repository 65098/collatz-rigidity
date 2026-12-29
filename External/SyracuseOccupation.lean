import SyracusePair
namespace SyracuseOccupation
open Finset Classical Clock24 CrossScale Erdos1135.Tao SyracuseBalance SyracusePair
noncomputable section

def law (t s : ℕ) (z : Z s) := (∑ v ∈ range (2^t), hit s z (odds v t) (run v t))/(2:ℝ)^t
def visits (T s : ℕ) (z : Z s) := ∑ t ∈ range T, law t s z

theorem pairZero (z : Z 0) (v t : ℕ) :
    hit 0 z (odds v (t+1)) (run v (t+1)) +
      hit 0 z (odds (2^t+v) (t+1)) (run (2^t+v) (t+1)) =
    hit 0 z (odds v t) (run v t) := by
  let a := odds v t
  let x := run v t
  have e := DeepFork.shadow v 1 t
  rw [mul_one,mul_one] at e
  rw [add_comm (2^t),odds,run,odds,run,e.1,e.2]
  have b : 3^a%2=1 := by rw [Nat.pow_mod];simp
  have f (y : ℕ) (q : y%2=1) : hit 0 z (a+y%2) (T y) = 0 := by simp [hit,q]
  have g : 2*z=z := by exact @Subsingleton.elim (Z 0) (by unfold Z;rw [pow_zero];infer_instance) _ _
  rcases (show x%2=0 ∧ (x+3^a)%2=1 ∨ x%2=1 ∧ (x+3^a)%2=0 by omega) with ⟨p,q⟩|⟨p,q⟩
  · rw [childE _ _ _ _ p,f _ q,g,add_zero]
  · rw [f _ p,childE _ _ _ _ q,congrE,g,zero_add]

theorem base (t : ℕ) (z : Z 0) : 2 * law (t+1) 0 z = law t 0 z := by
  unfold law
  rw [pow_succ 2 t,mul_two,sum_range_add,←sum_add_distrib]
  simp_rw [pairZero]
  rw [pow_succ]
  field_simp

theorem step (t s : ℕ) (z : Z (s+1)) :
    2 * law (t+1) (s+1) z = law t (s+1) (2*z) +
      ∑ y : Z s, if syracStep s y 1 = z then law t s y else 0 := by
  unfold law
  rw [pow_succ 2 t,mul_two,sum_range_add,←sum_add_distrib]
  simp_rw [pair]
  rw [sum_add_distrib,pow_succ (2:ℝ) t]
  have e (y : Z s) : (if syracStep s y 1 = z then
      (∑ v ∈ range (2^t), hit s y (odds v t) (run v t))/(2:ℝ)^t else 0) =
      (∑ v ∈ range (2^t), if syracStep s y 1 = z then hit s y (odds v t) (run v t) else 0) /
        (2:ℝ)^t := by split <;> simp_all
  simp_rw [e]
  rw [←sum_div,sum_comm (s:=univ)]
  unfold upSum
  field_simp

theorem advance (T s : ℕ) (z : Z (s+1)) :
    2 * visits (T+1) (s+1) z = visits T (s+1) (2*z) +
      ∑ y : Z s, if syracStep s y 1 = z then visits T s y else 0 := by
  have g : law 0 (s+1) z = 0 := by simp [law,hit,odds]
  unfold visits
  rw [sum_range_succ',g,add_zero,mul_sum]
  simp_rw [step]
  rw [sum_add_distrib,sum_comm (s:=range T) (t:=univ)]
  congr 1
  apply sum_congr rfl
  intro y _
  by_cases h : syracStep s y 1 = z <;> simp [h]

theorem bound (T s : ℕ) (z : Z s) : visits T s z ≤ 2*P s z := by
  induction T generalizing s with
  | zero =>
    have p : 0 ≤ P s z := ENNReal.toReal_nonneg
    simp [visits,p]
  | succ T ih =>
    cases s with
    | zero =>
      have e : P 0 z = 1 := by
        have a : z=0 := by exact @Subsingleton.elim (Z 0) (by unfold Z;rw [pow_zero];infer_instance) _ _
        simp [a,P,syracPMFMassVector,syracPMF]
      have g : law 0 0 z = 1 := by
        have a : (0 : Z 0) = z := by exact @Subsingleton.elim (Z 0) (by unfold Z;rw [pow_zero];infer_instance) _ _
        unfold law;rw [pow_zero,sum_range_one];simp [hit,odds,run,a]
      have h : 2*visits (T+1) 0 z = visits T 0 z + 2 := by
        unfold visits
        rw [sum_range_succ',g,mul_add,mul_sum,mul_one]
        simp_rw [base]
      linarith [ih 0 z]
    | succ s =>
      have m : (∑ y : Z s, if syracStep s y 1 = z then visits T s y else 0) ≤
          2*∑ y : Z s, if syracStep s y 1 = z then P s y else 0 := by
        rw [mul_sum]
        apply sum_le_sum
        intro y _
        split
        · exact ih _ _
        simp
      linarith only [advance T s z,balance s z,m,ih (s+1) (2*z)]
#print axioms bound
end
end SyracuseOccupation
