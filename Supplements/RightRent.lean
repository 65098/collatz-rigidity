import RightPhase
namespace RightRent
open StripGateClock StripGateBlocks StripGateShare RightPhase Finset Filter
noncomputable section
def plan (Z : Plan) : Plan := fun q j => phases j (precision q) (Z q j)

theorem bits (q : ℕ) : (2:ℝ)^gate q ≤ 24*((q:ℝ)+1)^2*2^precision q := by
  have p : gate q ≤ gap ((q+1)^2)+1+precision q := by unfold precision;omega
  have e : 2^(gap ((q+1)^2)+1) ≤ 24*(q+1)^2 := by
    have z := Nat.log2_self_le (by positivity : 6*(q+1)^2≠0)
    unfold gap
    rw [pow_succ,pow_succ];omega
  have h := Nat.pow_le_pow_right (by decide : 0<2) p
  rw [pow_add] at h
  exact_mod_cast h.trans (Nat.mul_le_mul_right _ e)

theorem exampleBound (Z : Plan) (q : ℕ)
    (p : ∀ j∈window q, (Z q j).card*(q+1)^6 ≤ 2^gate q) :
    rent (plan Z) q ≤ 480*(1/((q:ℝ)+1)^2) := by
  have e (j) (u : j∈window q) : bill (plan Z q j) (precision q) ≤ 240/((q:ℝ)+1)^2 := by
    have b : ((Z q j).card:ℝ)*((q:ℝ)+1)^6 ≤ 2^gate q := by exact_mod_cast p j u
    have a : (j:ℝ) ≤ ((q:ℝ)+1)^2 := by exact_mod_cast (mem_Ico.mp u).2.le
    unfold bill
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    apply le_of_mul_le_mul_right _ (by positivity : 0<((q:ℝ)+1)^2)
    have t : ((plan Z q j).card:ℝ) ≤ 10*((q:ℝ)+1)^2*(Z q j).card := by
      have r : ((plan Z q j).card:ℝ) ≤ 10*(j:ℝ)*(Z q j).card := by exact_mod_cast size j (precision q) (Z q j)
      exact r.trans (by gcongr)
    calc
      _ ≤ 10*((q:ℝ)+1)^2*(Z q j).card*((q:ℝ)+1)^2*((q:ℝ)+1)^2 := by gcongr
      _ = 10*(((Z q j).card:ℝ)*((q:ℝ)+1)^6) := by ring
      _ ≤ _ := by linarith only [b.trans (bits q)]
  unfold rent
  rw [div_le_iff₀ (by positivity)]
  apply (sum_le_sum e).trans
  rw [sum_const,nsmul_eq_mul]
  have h : (window q).card ≤ 2*(q+1) := by
    unfold window
    rw [Nat.card_Ico,show (q+1)^2=q^2+2*q+1 by ring];omega
  have w : ((window q).card:ℝ) ≤ 2*((q:ℝ)+1) := by exact_mod_cast h
  field_simp
  linarith
theorem paid (Z : Plan)
    (p : ∀ᶠ q in atTop, ∀ j∈window q, (Z q j).card*(q+1)^6 ≤ 2^gate q) :
    Summable (rent (plan Z)) := by
  have a : Summable (fun q : ℕ => 1/((q:ℝ)+1)^2) := by
    simpa using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1<2))
  apply Summable.of_norm_bounded_eventually (a.mul_left 480)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [p] with q u
  rw [Real.norm_of_nonneg (by unfold rent bill;positivity : 0 ≤ rent (plan Z) q)]
  exact exampleBound Z q u
#print axioms bits
#print axioms exampleBound
#print axioms paid
end
end RightRent
