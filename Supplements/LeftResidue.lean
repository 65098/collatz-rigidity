import CapPrefixGap
import CapResidue
import ForestJointGap

namespace LeftResidue
open Finset UnitWord CapPrefix
variable {n d y M : ℕ} {A : Finset (List ℕ)}
theorem relaxedPrice {B : ℕ} (E : Finset ℕ) (m : 0<M)
    (h : ∀ w ∈ A, legal y w ∧ w.length=n ∧ w.sum=d ∧ relaxed B w) :
    (∑ w ∈ A with endpoint y w % M ∈ E, factor n d) ≤
      E.card * (4*(2:ℝ)^B/M + factor n d) := by
  apply CapResidue.gap E m (by positivity)
  intro w hw
  obtain ⟨p,l,s,r⟩ := h w hw
  have a := relaxed_gap p r
  rw [l,s] at a
  exact ⟨p,l,s,a.1,a.2.trans (mul_le_of_le_one_right (by positivity)
    (sub_le_self _ (by positivity)))⟩

theorem central (m : 0<M)
    (h : ∀ w ∈ A, legal y w ∧ w.length=n ∧ w.sum=d ∧ relaxed 0 w)
    (cap : (M:ℝ)≤2^d/3^n) {c : ℝ}
    (low : c / Real.sqrt n ≤ ∑ _w ∈ A, factor n d) :
    c / Real.sqrt n * M ≤ 5 * ((A.image fun w => endpoint y w % M).card:ℝ) ∧
    ∀ E : Finset ℕ, 10 * (E.card:ℝ) ≤ c / Real.sqrt n * M →
      c / Real.sqrt n / 2 ≤ ∑ w ∈ A with endpoint y w % M ∉ E, factor n d := by
  have p : (0:ℝ)<M := by exact_mod_cast m
  have f : factor n d * M ≤ 1 := by
    unfold factor
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul,mul_comm]
    exact (le_div_iff₀ (by positivity)).mp cap
  have fee (E : Finset ℕ) :
      (∑ w ∈ A with endpoint y w % M ∈ E, factor n d) * M ≤ 5 * (E.card:ℝ) := by
    apply (mul_le_mul_of_nonneg_right (relaxedPrice E m h) p.le).trans
    rw [mul_assoc,add_mul,div_mul_cancel₀ _ p.ne',pow_zero,mul_one,mul_comm 5]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  constructor
  · have r := fee (A.image fun w => endpoint y w % M)
    rw [filter_true_of_mem (fun w hw => mem_image_of_mem _ hw)] at r
    exact (mul_le_mul_of_nonneg_right low p.le).trans r
  intro E b
  have a := sum_filter_add_sum_filter_not A (fun w => endpoint y w % M ∈ E) (fun _ => factor n d)
  apply le_of_mul_le_mul_right _ p
  have z := mul_le_mul_of_nonneg_right (low.trans_eq a.symm) p.le
  rw [add_mul] at z
  linarith [fee E]

open GuardLinkWordTight GuardLinkWordBand GuardLinkPoolPhase ForestGateFamily ForestGateUniversal ForestPoolPairs
open IslandPortRatioPoolWord IslandPortRatioPoolMatch IslandPortRatioPalette GuardDualSlope GuardDualTable StripTriStamp IslandPortRatioRelay
theorem gapIff {P Q : Pair n} (p : real P) (q : real Q) (k : key P=key Q)
    {x y X Y} (s : x∈rows P) (t : y∈rows P) (S : X∈rows Q) (T : Y∈rows Q)
    {j : Col n} {b : Bool} (h : value P j b x=value Q j b X)
    (g : value P j b y=value Q j b Y) :
    (2:ℤ)^d * |err P Q j b x X-err P Q j b y Y| < a P j b ↔
      delta P Q x X=delta P Q y Y := by
  refine ⟨ForestJointGap.equal p q k s t S T h g,fun e => ?_⟩
  rw [line p q k s t S T h g,e,sub_self,mul_zero,abs_zero,mul_zero]
  unfold a IslandPortRatioRelay.mult
  split <;> positivity
#print axioms relaxedPrice
#print axioms central
#print axioms gapIff
end LeftResidue
