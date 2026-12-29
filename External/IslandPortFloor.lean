-- Lean 4.30.0-rc2. Lower bounds on the price of listing every output.
import IslandPortTower
namespace IslandPortFloor
open IslandPortTower IslandPortCharge IslandLadderLog IslandRestart SummitResidue
open GuardArmWalk WordCover Classical PrimitiveRoots CrossScale Clock24
noncomputable section

def D (i x : ℕ) := (odds x i:ℝ)-odds (x+1) i
theorem flip (x i : ℕ) :
    D (i+1) x+D (i+1) (2^i+x)=2*D i x := by
  have q (y : ℕ) : (odds y (i+1):ℝ)+odds (2^i+y) (i+1)=2*odds y i+1 := by
    have e := DeepFork.shadow y 1 i
    have o : 3^odds y i%2=1 := by rw [Nat.pow_mod];simp
    rw [add_comm (2^i),← mul_one (2^i),odds,odds.eq_2 _ i,e.1,e.2,mul_one]
    exact_mod_cast (by omega : odds y i+run y i%2+
      (odds y i+(run y i+3^odds y i)%2)=2*odds y i+1)
  unfold D
  rw [add_assoc (2^i) x 1];linarith [q x,q (x+1)]

theorem average (i : ℕ) (p : 1≤ i) :
    (2:ℝ)^i≤∑ x ∈ Finset.range (2^i), |D i x| := by
  induction i,p using Nat.le_induction with
  | base => norm_num [D,odds,run,Finset.sum_range_succ]
  | succ i _ ih =>
    rw [pow_succ',pow_succ 2 i,mul_two,Finset.sum_range_add,← Finset.sum_add_distrib]
    apply (mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ)≤2)).trans
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    have u := abs_add_le (D (i+1) x) (D (i+1) (2^i+x))
    rwa [flip,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at u

theorem lower (i : ℕ) (p : 1≤ i) :
    (2:ℝ)^i ≤ i*(tally (Bad i) (2^i):ℝ) := by
  apply (average i p).trans
  rw [asSum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  by_cases q : Bad i x
  · rw [bit,if_pos q,Nat.cast_one,mul_one]
    have a (y : ℕ) : (odds y i:ℝ)≤ i := by exact_mod_cast Competition.oddsBound y i
    unfold D
    have z (y : ℕ) := Nat.cast_nonneg (α:=ℝ) (odds y i)
    exact abs_le.mpr (by constructor <;> linarith [a x,a (x+1),z x,z (x+1)])
  have u := not_not.mp q
  simp [D,u.2,bit,q]

private theorem aux (k d r h : ℕ) (u : d+8*k=h) (b : r≤d+k) (m : 1≤r) :
    6*(k:ℝ)+2 ≤ (budget k d r:ℝ)*(6*h+1:ℝ)*2^(7*k)/2^h := by
  have c := lower r m
  have q : (r:ℝ)≤6*h+1 := by exact_mod_cast (by omega : r≤6*h+1)
  have t := c.trans (mul_le_mul_of_nonneg_right q (Nat.cast_nonneg _))
  change 6*(k:ℝ)+2 ≤ (budget k d r:ℝ)*(6*h+1:ℝ)*2^(7*k)/2^h
  rw [le_div_iff₀ (by positivity)]
  unfold budget;push_cast
  calc
    _ = (6*k+2:ℝ)*2^(d+k-r)*2^(7*k)*2^r := by
      rw [mul_assoc,← pow_add,mul_assoc,← pow_add,
        show d+k-r+(7*k+r)=h by omega]
    _ ≤ _ := (mul_le_mul_of_nonneg_left t
      (by positivity : (0:ℝ)≤(6*k+2:ℝ)*2^(d+k-r)*2^(7*k))).trans (le_of_eq (by ring))
set_option maxRecDepth 16384 in
theorem fullLoss {h : ℕ} (a : Ready h) :
    (6*step h+2:ℝ) ≤ (budget (step h) (depth h) (root h^2):ℝ)*
      (6*h+1:ℝ)*(2:ℝ)^(7*step h)/2^h := by
  let k := step h
  let d := depth h
  let r := root h^2
  have u : d+8*k=h := by unfold d k depth;have := a.1;omega
  have b : r≤d+k := Nat.sqrt_le' _
  have m : 1≤r := by
    have t : 0<k := by unfold k step;positivity
    have v : 1≤d+k := by omega
    exact one_le_pow₀ (Nat.le_sqrt.mpr (by simpa using v : 1*1≤d+k))
  exact aux k d r h u b m
#print axioms lower
#print axioms fullLoss
end
end IslandPortFloor
