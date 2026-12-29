-- Lean 4.30.0-rc2. A reciprocal bound on the normalized affine defect on a whole path.
import StripPoolShieldCap
namespace StripPoolLoss
open GuardDualFuture ForestGateFamily GuardDualTable StripPoolAfter StripPoolClock
open StripNearTest StripPreSpan StripPoolCharge FloorVisits CrossScale Clock24 Finset
open GuardLinkTopWindow ForestLateList StripFuzzySpan StripPoolSample
noncomputable section
variable {n x y z v t u r s p q l m a b : ℕ}
open GateTest
def toll (x t : ℕ) : ℝ :=
  ∑ i∈range t, if run x i % 2=0 then 0 else 1/(3*(run x i:ℝ)+1)

theorem affine (x t : ℕ) :
    2^t*(run x t:ℝ) ≤ 3^odds x t*(x:ℝ)+toll x t*(2^t*(run x t:ℝ)) := by
  induction t with
  | zero => simp [run,odds,toll]
  | succ t ih =>
    have e : 0≤toll x t := by
      unfold toll;apply sum_nonneg;intro i _;split <;> positivity
    rw [show toll x (t+1)=toll x t+(if run x t%2=0 then 0 else 1/(3*(run x t:ℝ)+1))
      by unfold toll;rw [sum_range_succ],odds,pow_succ (2:ℝ)]
    by_cases h : run x t%2=0
    · have l : 2*(run x (t+1):ℝ)=run x t := by
        exact_mod_cast (show 2*run x (t+1)=run x t by rw [run];unfold T;rw [if_pos h];omega)
      rw [h,if_pos rfl,add_zero (toll x t),Nat.add_zero,mul_assoc,l]
      exact ih
    have l : 2*(run x (t+1):ℝ)=3*(run x t:ℝ)+1 := by
      exact_mod_cast (show 2*run x (t+1)=3*run x t+1 by rw [run];unfold T;rw [if_neg h];omega)
    rw [if_neg h,show run x t%2=1 by omega,pow_succ,mul_assoc,l,add_mul (toll x t)]
    have w : 1/(3*(run x t:ℝ)+1)*(2^t*(3*(run x t:ℝ)+1))=2^t := by
      rw [mul_left_comm,one_div,inv_mul_cancel₀ (by positivity),mul_one]
    rw [w]
    linarith only [ih,mul_nonneg e (by positivity : (0:ℝ)≤2^t)]

theorem budget (L : Landing (2^height n) x z t) :
    (3*(2:ℝ)^height n+1)*toll x t ≤ odds x t := by
  have h := L.2.2
  clear L
  induction t with
  | zero => simp [toll,odds]
  | succ t ih =>
    have k := ih (fun i p => h i (by omega))
    rw [show toll x (t+1)=toll x t+(if run x t%2=0 then 0 else 1/(3*(run x t:ℝ)+1))
      by unfold toll;rw [sum_range_succ],odds,mul_add,Nat.cast_add]
    apply add_le_add k
    by_cases u : run x t%2=0
    · simp [u]
    rw [if_neg u,show run x t%2=1 by omega,Nat.cast_one,←mul_div_assoc,mul_one,
      div_le_one (by positivity)]
    have w : (2:ℝ)^height n ≤ run x t := by exact_mod_cast (h t (Nat.lt_succ_self t)).le
    linarith only [w]

theorem tight {k : ℕ} (h : ((k:ℝ)+1)*toll x t ≤ 1) :
    k*(2^t*run x t)≤(k+1)*(3^odds x t*x) := by
  have b : (k:ℝ)*(2^t*(run x t:ℝ)) ≤ ((k:ℝ)+1)*(3^odds x t*(x:ℝ)) := by
    linarith only [mul_le_mul_of_nonneg_left (affine x t) (by positivity : (0:ℝ)≤(k:ℝ)+1),
      mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ)≤2^t*(run x t:ℝ))]
  exact_mod_cast b
#print axioms affine
#print axioms budget
#print axioms tight
end
end StripPoolLoss
