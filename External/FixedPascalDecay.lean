/-
Copyright 2026 Lech Mazur
SPDX-License-Identifier: Apache-2.0

Adapted from Erdos1135/ND/PositiveDensity/ExplicitCanonicalPrimitiveCoefficient.lean
and ExplicitNumericalPrimitiveDecay.lean. See the upstream LICENSE and NOTICE.
Changes: bound the nonnegative Pascal expectation and then apply the
fixed-sum comparison instead of the marginal character bridge.
-/
import FixedPascalHold
import Erdos1135.ND.PositiveDensity.ExplicitNumericalPrimitiveDecay

namespace FixedPascal
open Erdos1135 Erdos1135.Tao Erdos1135.ND.PositiveDensity
noncomputable section

def envelopeDecay (A : ℕ) (C : ℝ) : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ xi : ZMod (3^n), zmodThreePrimitive n xi →
    taoSection7PairSourceEnvelope n xi (n/2) 1 0 ≤ C / (n:ℝ)^A

theorem primitive
    {A C : ℕ} {epsilon : ℝ}
    (he0 : 0 ≤ epsilon) (he1 : epsilon ≤ 1)
    (hC : TaoSection7Prop78Threshold A epsilon C)
    (hmono : ∀ (n : ℕ) (xi : ZMod (3 ^ n)), zmodThreePrimitive n xi →
      ∀ m : ℕ, C ≤ m → m ≤ n / 2 →
        taoSection7SourceActualQmAtCutoff n A m xi epsilon ≤
          taoSection7SourceActualQmAtCutoff n A (m - 1) xi epsilon) :
    envelopeDecay A ((32 * (A : ℝ) * C) ^ A) := by
  intro n hn xi hxi
  have hpoint := explicitRenewal_pointwise_of_monotonicity he0 hC (hmono n xi hxi)
  have hH := taoSection7SourceActualQ_outer736_of_pointwise_decay
    (A := A) (D := (C : ℝ) ^ A) (by omega : 0 < n) he0 (by positivity) hpoint
  have hK : (C : ℝ) ^ A * (8 : ℝ) ^ A * taoSection7Geom4PolynomialMoment A ≤
      (32 * (A : ℝ) * C) ^ A := by
    calc
      _ ≤ (C : ℝ) ^ A * (8 : ℝ) ^ A * (4 * (A : ℝ)) ^ A :=
        mul_le_mul_of_nonneg_left (explicitRenewal_geom4_moment_pow A) (by positivity)
      _ = _ := by
        rw [← mul_pow, ← mul_pow]
        congr 1
        ring
  exact (hold n xi he0 he1).trans
    (hH.trans (div_le_div_of_nonneg_right hK (by positivity)))

attribute [local irreducible] explicitRenewal_fixed

private theorem threshold_data
    {constants : TaoSection7Lemma710Constants} {A E : ℕ}
    (fixed : TaoSection7Case3FixedParameters constants A (explicitRenewalEpsilon E))
    (S0 L : ℕ) : TaoSection7Prop78Threshold A (explicitRenewalEpsilon E)
      (explicitRenewalMonotonicityThreshold fixed S0 L) := by
  refine ⟨?_⟩
  exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

private theorem coefficient_cast (A C : ℕ) :
    (((32 * A * C) ^ A : ℕ) : ℝ) = (32 * (A : ℝ) * C) ^ A := by
  push_cast
  rfl

private theorem recast {A C : ℕ} (h : envelopeDecay A ((32 * (A : ℝ) * C) ^ A)) :
    envelopeDecay A (((32 * A * C) ^ A : ℕ) : ℝ) :=
  (congrArg (envelopeDecay A) (coefficient_cast A C)).mpr h

theorem fixed {E : ℕ} (hE : 20 ≤ E)
    (L : ℕ)
    (hmass : ∀ start s,
      (1 / 2 : ℝ) ≤
        ((Tao.TaoSection7Lemma77.lemma77CanonicalFirstPassageEndpointPMF start s).toOuterMeasure
          (Tao.TaoSection7Lemma77.lemma77CanonicalLocalizedEndpointEvent s L)).toReal)
    (hcollar : taoSection7Case2HorizontalCollar L ^ 2 + (L : ℝ) ^ 2 ≤
      taoSection7TriangleSeparation (explicitRenewalEpsilon E) ^ 2) :
    envelopeDecay 6409 (explicitRenewalPrimitiveCoefficientAt hE L : ℝ) := by
  let scalar := explicitRenewal_scalar hE
  let fixed := explicitRenewal_fixed hE
  let S0 := 2 ^ 34 * (fixed.Pmax + 1)
  have hC := threshold_data fixed S0 L
  have hmono := explicitRenewal_monotonicity (by norm_num : 1 ≤ (6409 : ℕ))
    fixed S0 (explicitRenewal_canonicalEStar hE) L hmass hcollar
  have h := primitive scalar.epsilon_pos.le
    (scalar.epsilon_le_one_hundredth.trans (by norm_num)) hC hmono
  delta explicitRenewalPrimitiveCoefficientAt
  exact recast h


theorem numerical : envelopeDecay 6409 (explicitRenewalPrimitiveCoefficient : ℝ) := by
  delta explicitRenewalPrimitiveCoefficient
  exact fixed (by norm_num : 20 ≤ (2 : ℕ)^170) (2^80)
    explicitRenewal_numericalLocalizedMass explicitRenewal_numericalCollar

theorem decay (S n : ℕ) (hn : 1 ≤ n) (xi : ZMod (3^n)) (hxi : zmodThreePrimitive n xi) :
    ‖coeff S n xi‖ ≤ (explicitRenewalPrimitiveCoefficient : ℝ) / (n:ℝ)^6409 :=
  (pascal S n xi).trans (numerical n hn xi hxi)

noncomputable def coeffInt (S : ℤ) (n : ℕ) (xi : ZMod (3^n)) : ℂ :=
  ∑' as : List ℕ+, ((geom2PNatListPMF n as).toReal : ℂ) *
    (if (taoTupleWeight as : ℤ) = S then taoSection7CharacterTerm n xi as else 0)

theorem decayInt (S : ℤ) (n : ℕ) (hn : 1 ≤ n) (xi : ZMod (3^n)) (hxi : zmodThreePrimitive n xi) :
    ‖coeffInt S n xi‖ ≤ (explicitRenewalPrimitiveCoefficient : ℝ) / (n:ℝ)^6409 := by
  cases S with
  | ofNat s => simpa only [coeffInt,Int.ofNat_eq_natCast,Nat.cast_inj,coeff] using decay s n hn xi hxi
  | negSucc s =>
    have z : coeffInt (Int.negSucc s) n xi = 0 := by
      unfold coeffInt
      trans ∑' _a : List ℕ+, (0:ℂ)
      swap
      · exact tsum_zero
      apply tsum_congr
      intro as
      rw [if_neg (by omega : (taoTupleWeight as : ℤ) ≠ Int.negSucc s), mul_zero]
    rw [z,norm_zero]
    positivity

#print axioms decayInt
#print axioms numerical
#print axioms decay
end
end FixedPascal
