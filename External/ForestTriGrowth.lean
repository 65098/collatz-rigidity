import StripTriCost
import StripGateDegree

namespace ForestTriGrowth
open StripTriCost StripTriStamp StripGateClock StripGateAvoid ForestGateUniversal Filter Finset

def C : ℕ := 2*(7^4*(2*3*(48*48)))^3*(6*7^4*2^3)

theorem polynomial {n h : ℕ} (r : InBlock h n) :
    poly n h ≤ C*((n+2)^6)^26 := by
  let J := (n+2)^6
  have l : h≤J := r.2
  have b : 0<J := by unfold J; positivity
  have z : radix n ≤ 48*J := by
    have t := Nat.log2_self_le (show 6*J≠0 by omega)
    change 2^((6*J).log2+1+2) ≤ _
    rw [pow_add,pow_succ];omega
  have a : (tags n).card ≤ (7*J)^4*(2*3*(48*J*(48*J))) := by
    simp only [tags,StripGateFixed.stamps,card_product,card_range]
    change ((6*J+1)*(6*J+1)*((6*J+1)*(6*J+1)))*(2*3*(radix n*radix n)) ≤ _
    rw [show (6*J+1)*(6*J+1)*((6*J+1)*(6*J+1))=(6*J+1)^4 by ring]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.mul_le_mul_left _ (Nat.mul_le_mul z z))
  have f : fee h ≤ 6*(7*J)^4*(2*J)^3 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      (Nat.pow_le_pow_left (by omega) _)
  apply (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 l) (Nat.pow_le_pow_left a 3)) f).trans_eq
  change _ = C*J^26
  have aux (J x y z w v : ℕ) :
      x*J*((y*J)^4*(x*z*(w*J*(w*J))))^3*(v*(y*J)^4*(x*J)^3) =
      x*(y^4*(x*z*(w*w)))^3*(v*y^4*x^3)*J^26 := by ring
  exact aux J 2 7 3 48 6

theorem eventuallySmall : ∀ᶠ n : ℕ in atTop, C*((n+2)^6)^26≤2^(n/4) := by
  have s := tendsto_pow_const_div_const_pow_of_one_lt 156 (by norm_num : (1:ℝ)<2)
  have c : 0<C := by unfold C;positivity
  obtain ⟨N,p⟩ := eventually_atTop.mp (s.eventually
    (gt_mem_nhds (by positivity : (0:ℝ)<1/((C:ℝ)*8^156))))
  filter_upwards [eventually_ge_atTop (max (4*N) 12)] with n v
  have r := p (n/4) (by omega)
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at r
  rw [← pow_mul]
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show n+2≤n/4*8 by omega) 156)).trans
  rw [mul_pow,mul_left_comm]
  exact_mod_cast r.le

theorem lower : ∀ᶠ n : ℕ in atTop, ∀ h, InBlock h n → ∀ d : ℕ, n/2≤d →
    2^(n/4) ≤ StripTriCost.lim n h d := by
  filter_upwards [eventuallySmall] with n v
  intro h r d l
  have z : 0<h := by have := r.1;omega
  have t : 0<(tags n).card := by
    simp only [tags,StripGateFixed.stamps,card_product,card_range,radix]; positivity
  apply (Nat.le_div_iff_mul_le (by unfold poly fee;positivity)).mpr
  apply (Nat.mul_le_mul_left _ ((polynomial r).trans v)).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTriGrowth.polynomial, #[`StripTriCost.poly, `Nat.log2_self_le]),
      (`ForestTriGrowth.eventuallySmall, #[`tendsto_pow_const_div_const_pow_of_one_lt]),
      (`ForestTriGrowth.lower, #[`ForestTriGrowth.polynomial, `ForestTriGrowth.eventuallySmall,
        `StripTriCost.lim])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTriGrowth
