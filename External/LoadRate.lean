import LoadSum
namespace LoadRate
open Finset Classical TimedClock RapidWeights LoadFiber LoadPath RapidCut RapidScale
open Filter Topology
noncomputable section
variable {M H : ℕ} {Z : Finset ℕ}

def C : ℕ := 210000000*81000000
def scaleCost (n : ℕ) := 2^(17*k n)*(k n)^3

theorem growth (n : ℕ) : coeff n*k n ≤ C*scaleCost n := by
  have b : bottom n ≤ 10000*k n := by
    have := RapidPath.logarithm n
    unfold bottom k
    omega
  have v : 1 ≤ k n := by unfold k;omega
  have t : 4*toll n+1 ≤ 81000000*k n := by unfold toll gap;omega
  have u := RapidScale.clocks n
  unfold RapidFiber.span factor at u
  have d := Nat.mul_le_mul_left (k n) (show 1 ≤ 2^(17*k n) from Nat.two_pow_pos _)
  have r : slots n ≤ 210000000*k n*2^(17*k n) := by
    unfold slots drift gap
    linarith only [b,u,d,Nat.zero_le (k n)]
  unfold coeff C scaleCost
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul r t)).trans
  exact le_of_eq (by ring)

theorem small (w : Window M H) (s : Z ⊆ targets H) (g : Z.card*scaleCost (bits M) ≤ H) :
    (LoadSum.weight M H Z : ℝ)/M ≤ ((LoadMask.except M).card:ℝ)/M + (C:ℝ)/k (bits M) := by
  apply (LoadSum.fraction w s).trans
  apply add_le_add le_rfl
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr (LoadSum.positive w))
    (Nat.cast_pos.mpr (show 0 < k (bits M) by unfold k;omega))]
  have d : Z.card*coeff (bits M)*k (bits M) ≤ C*H := by
    rw [mul_assoc]
    apply (Nat.mul_le_mul_left _ (growth _)).trans
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ g
  exact_mod_cast d

theorem uniform (ε : ℝ) (p : 0 < ε) :
    ∀ᶠ M in atTop, ∀ H, (bits M)^12 ≤ H → H ≤ 2^bottom (bits M) →
      ∀ Z ⊆ targets H, Z.card*scaleCost (bits M) ≤ H → (LoadSum.weight M H Z : ℝ)/M < ε := by
  have h : Tendsto (fun M => (C:ℝ)/k (bits M)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp RapidLimit.huge)
  have g := LoadMask.negligible.add h
  rw [add_zero] at g
  filter_upwards [g.eventually (gt_mem_nhds p),eventually_gt_atTop 0,
    RapidLimit.large.eventually (eventually_ge_atTop (2^60))] with M e a b
  intro H l u Z s d
  exact (small ⟨a,b,l,u⟩ s d).trans_lt e

theorem fits (n : ℕ) : n^12 ≤ 2^bottom n := by
  have w := RapidPath.big n
  apply (Nat.pow_le_pow_left (show n ≤ 2^scale n by omega) 12).trans
  rw [←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by unfold bottom;omega)

theorem mild {n : ℕ} (p : 2^60 ≤ n) : scaleCost n ≤ n := by
  have a : k n ≤ 2^(k n-1) := by
    have y := Nat.lt_two_pow_self (n:=k n-1)
    omega
  unfold scaleCost
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a 3)).trans
  rw [←pow_mul,←pow_add]
  have d := (Nat.le_log2 (show n≠0 by omega)).mpr p
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by unfold k;omega)).trans
    (Nat.log2_self_le (by omega))

theorem polynomial (ε : ℝ) (p : 0 < ε) :
    ∀ᶠ M in atTop, ∀ Z ⊆ targets ((bits M)^12), Z.card ≤ (bits M)^11 →
      (LoadSum.weight M ((bits M)^12) Z : ℝ)/M < ε := by
  filter_upwards [uniform ε p,RapidLimit.large.eventually (eventually_ge_atTop (2^60))] with M h a
  intro Z s d
  apply h _ le_rfl (fits _) Z s
  exact (Nat.mul_le_mul d (mild a)).trans (pow_succ _ 11).ge
#print axioms polynomial
end
end LoadRate
