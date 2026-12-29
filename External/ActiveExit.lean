-- No residue-distribution input. Simultaneous bound for every low cut
-- below 2^r, high exit, total odd budget and target, even chosen per edge.
import ActiveQuarter
import InversePrefix
namespace ActiveExit
open InverseExit AdjacentSmall SummitResidue PrimitiveRoots WordCover OddCharge
open Clock24 CrossScale Classical ActiveWalk
noncomputable section

def splitExit (r x : ℕ) := ∃ L A K a, L<2^r ∧ ¬ (Bill L A K x a ↔ Bill L A K (x+1) a)

theorem badWord {r t x : ℕ} (p : 2^(t+r)≤x) (d : splitExit r x) :
    Bad t (x%2^t) := by
  obtain ⟨L,A,K,a,l,u⟩ := d
  have b : 2^t*L<x := lt_of_lt_of_le
    (by rw [pow_add];exact Nat.mul_lt_mul_of_pos_left l (Nat.two_pow_pos _)) p
  by_contra w
  obtain ⟨e,q⟩ := (AdjacentLagExact.balancedMod x t).mpr w
  apply u
  rw [InversePrefix.cut b, InversePrefix.cut (show 2^t*L<x+1 by omega),e,q]

theorem periodic (x t : ℕ) : gap x t=gap (x%2^t) t := by
  have l := (DeepFork.shadow (x%2^t) (x/2^t) t).1
  have w := (DeepFork.shadow (x%2^t+1) (x/2^t) t).1
  rw [Nat.mod_add_div] at l
  rw [Nat.add_right_comm,Nat.mod_add_div] at w
  unfold gap;rw [l,w]

def part (r t k i : ℕ) :=
  splitExit r (2^(t+r)+i) ∧ gap (2^(t+r)+i) t≤k
def mass (r t k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (2^(t+r)), if part r t k i then (2^(t+r)+(i:ℝ))⁻¹ else 0

theorem cell (r t k i : ℕ) (e : part r t k i) : active k t (i%2^t) := by
  have h := badWord (t:=t) (Nat.le_add_right _ i) e.1
  have w := e.2
  rw [periodic] at w
  have z : (2^(t+r)+i)%2^t=i%2^t := by
    rw [pow_add,Nat.add_comm, Nat.add_mul_mod_self_left]
  rw [z] at h w
  exact ⟨h,w⟩

theorem count (r t k : ℕ) :
    (tally (part r t k) (2^(t+r)) : ℝ) ≤ (2:ℝ)^r*tally (active k t) (2^t) := by
  suffices tally (part r t k) (2^(t+r)) ≤ 2^r*tally (active k t) (2^t) by exact_mod_cast this
  rw [← repeatCount _ _ (Nat.two_pow_pos _) (2^r),pow_add,Nat.mul_comm (2^t)]
  apply HubVariance.mono
  intro i _
  by_cases p : part r t k i
  · simp [bit,p,cell r t k i p]
  · simp [bit,p]
theorem reciprocal (r t k : ℕ) : mass r t k ≤ ActiveWalk.rate k t := by
  have a (n : ℕ) :
      (∑ i ∈ Finset.range n, if part r t k i then (2^(t+r)+(i:ℝ))⁻¹ else 0) * 2^(t+r) ≤
        (tally (part r t k) n:ℝ) := by
    induction n with
    | zero => simp [tally,bill]
    | succ n ih =>
      rw [Finset.sum_range_succ,add_mul]
      unfold tally;rw [bill,Nat.cast_add]
      apply add_le_add ih
      by_cases e : part r t k n
      · simp only [if_pos e,bit,Nat.cast_one]
        rw [inv_mul_le_iff₀ (by positivity),mul_one]
        exact le_add_of_nonneg_right (by positivity)
      · simp [e,bit]
  have u := le_trans (a _) (count r t k)
  change mass r t k * 2^(t+r)≤_ at u
  unfold ActiveWalk.rate
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0<(2:ℝ)^r)
  rw [pow_add] at u
  linarith only [u]

theorem uniform : ∃ C : ℝ, 0≤C ∧ ∀ r k H n : ℕ, 1≤H →
    (H:ℝ)*(∑ i ∈ Finset.range n, mass r (H^2+i) k) ≤ C*(k+1:ℝ)^2 := by
  obtain ⟨D⟩ := existsBudget
  refine ⟨Sharp.scale D, Sharp.scalePos D,?_⟩
  intro r k H n p
  apply le_trans _ (Sharp.tail D k H n p)
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => reciprocal r _ k)) (by positivity)
#print axioms badWord
#print axioms uniform
end
end ActiveExit
