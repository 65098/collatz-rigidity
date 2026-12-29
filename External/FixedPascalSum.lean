/-
Copyright 2026 Lech Mazur
SPDX-License-Identifier: Apache-2.0

Adapted from Erdos1135/Tao/Fourier/Section7PairExpectation.lean
in Explicit Positive-Density Collatz Convergence in Logarithmic Time.
See upstream BASELINE_LICENSE and BASELINE_NOTICE.
Further adaptation of FixedPascal.lean: retain its private pair-fibre
recurrences here, reusing the public value and coefficient definitions.
The new comparison sums all disjoint masks before applying the envelope.
-/
import FixedPascalDecay
open scoped BigOperators
open Erdos1135 Erdos1135.Tao Erdos1135.ND.PositiveDensity Finset
namespace FixedPascal
variable (S : ℕ)
private theorem value_summable
    (N : ℕ) (xi : ZMod (3 ^ N)) (k : ℕ) (j : ℕ+) (s : ℕ) :
    Summable fun as : List ℕ+ =>
      ((geom2PNatListPMF k as).toReal : ℂ) *
        masked S N xi j s as := by
  refine Summable.of_norm_bounded
    (pmf_summable_toReal (geom2PNatListPMF k)) ?_
  intro as
  simp [masked,apply_ite norm,norm_taoSection7PairExpansionFrom_eq_one]
  split <;> simp

private theorem pmf_tsum_toReal_eq_one
    {α : Type*} (p : PMF α) :
    (∑' a : α, (p a).toReal) = 1 := by
  rw [← ENNReal.tsum_toReal_eq]
  · rw [PMF.tsum_coe]
    norm_num
  · intro a
    exact PMF.apply_ne_top p a

private theorem taoSection7PairSourceEnvelope_summable
    (N : ℕ) (xi : ZMod (3 ^ N)) (m j s : ℕ) :
    Summable fun bs : List ℕ =>
      (taoSection7PascalSourceListPMF m bs).toReal *
        taoSection7FactorProductFrom
          (taoSection7SourceFThreeFactor N xi) j s bs := by
  refine Summable.of_norm_bounded
    (pmf_summable_toReal (taoSection7PascalSourceListPMF m)) ?_
  intro bs
  have hnonneg := taoSection7FactorProductFrom_nonneg
    (taoSection7SourceFThreeFactor_nonneg N xi) j s bs
  have hle := taoSection7FactorProductFrom_le_one
    (taoSection7SourceFThreeFactor_nonneg N xi)
    (taoSection7SourceFThreeFactor_le_one N xi) j s bs
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg ENNReal.toReal_nonneg hnonneg)]
  simpa using mul_le_of_le_one_right ENNReal.toReal_nonneg hle

private theorem tsum_list_eq_tsum_twoCons_of_nil_singleton_zero
    {α E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [T2Space E]
    (f : List α → E) (h0 : f [] = 0) (h1 : ∀ a, f [a] = 0) :
    (∑' as : List α, f as) =
      ∑' x : (α × α) × List α,
        f (x.1.1 :: x.1.2 :: x.2) := by
  classical
  let g : (α × α) × List α → List α :=
    fun x => x.1.1 :: x.1.2 :: x.2
  have hg : Function.Injective g := by
    rintro ⟨⟨a₁, a₂⟩, as⟩ ⟨⟨b₁, b₂⟩, bs⟩ hab
    simp [g] at hab ⊢
    exact ⟨⟨hab.1, hab.2.1⟩, hab.2.2⟩
  have hsupp : Function.support f ⊆ Set.range g := by
    intro as has
    cases as with
    | nil => exact False.elim (has h0)
    | cons a tail =>
        cases tail with
        | nil => exact False.elim (has (h1 a))
        | cons b bs => exact ⟨((a, b), bs), rfl⟩
  exact (hg.tsum_eq (f := f) hsupp).symm

private theorem tsum_list_eq_tsum_cons_of_nil_zero
    {α E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [T2Space E]
    (f : List α → E) (h0 : f [] = 0) :
    (∑' as : List α, f as) =
      ∑' x : α × List α, f (x.1 :: x.2) := by
  classical
  let g : α × List α → List α := fun x => x.1 :: x.2
  have hg : Function.Injective g := by
    rintro ⟨a, as⟩ ⟨b, bs⟩ hab
    simp [g] at hab ⊢
    exact hab
  have hsupp : Function.support f ⊆ Set.range g := by
    intro as has
    cases as with
    | nil => exact False.elim (has h0)
    | cons a tail => exact ⟨(a, tail), rfl⟩
  exact (hg.tsum_eq (f := f) hsupp).symm

private theorem taoSection7PairSourceEnvelope_succ
    (N : ℕ) (xi : ZMod (3 ^ N)) (m : ℕ) (j s : ℕ) :
    taoSection7PairSourceEnvelope N xi (m + 1) j s =
      ∑' b : ℕ,
        (taoSection7PascalSourcePMF b).toReal *
          taoSection7SourceFThreeFactor N xi j s b *
          taoSection7PairSourceEnvelope N xi m (j + 1) (s + b) := by
  unfold taoSection7PairSourceEnvelope
  have hnil :
      (taoSection7PascalSourceListPMF (m + 1) []).toReal *
          taoSection7FactorProductFrom
            (taoSection7SourceFThreeFactor N xi) j s [] = 0 := by
    rw [taoSection7PascalSourceListPMF_succ_apply_nil]
    simp
  calc
    (∑' bs : List ℕ,
        (taoSection7PascalSourceListPMF (m + 1) bs).toReal *
          taoSection7FactorProductFrom
            (taoSection7SourceFThreeFactor N xi) j s bs) =
        ∑' x : ℕ × List ℕ,
          (taoSection7PascalSourceListPMF (m + 1)
              (x.1 :: x.2)).toReal *
            taoSection7FactorProductFrom
              (taoSection7SourceFThreeFactor N xi) j s
              (x.1 :: x.2) := by
      exact tsum_list_eq_tsum_cons_of_nil_zero _ hnil
    _ = ∑' x : ℕ × List ℕ,
          (taoSection7PascalSourcePMF x.1).toReal *
            taoSection7SourceFThreeFactor N xi j s x.1 *
            ((taoSection7PascalSourceListPMF m x.2).toReal *
              taoSection7FactorProductFrom
                (taoSection7SourceFThreeFactor N xi)
                (j + 1) (s + x.1) x.2) := by
      apply tsum_congr
      intro x
      rw [taoSection7PascalSourceListPMF_succ_apply_cons,
        ENNReal.toReal_mul, taoSection7FactorProductFrom]
      ring
    _ = ∑' b : ℕ,
          (taoSection7PascalSourcePMF b).toReal *
            taoSection7SourceFThreeFactor N xi j s b *
            (∑' bs : List ℕ,
              (taoSection7PascalSourceListPMF m bs).toReal *
                taoSection7FactorProductFrom
                  (taoSection7SourceFThreeFactor N xi)
                  (j + 1) (s + b) bs) := by
      have hmass : Summable fun x : ℕ × List ℕ =>
          (taoSection7PascalSourcePMF x.1).toReal *
            (taoSection7PascalSourceListPMF m x.2).toReal :=
        Summable.mul_of_nonneg
          (f := fun b : ℕ => (taoSection7PascalSourcePMF b).toReal)
          (g := fun bs : List ℕ =>
            (taoSection7PascalSourceListPMF m bs).toReal)
          (pmf_summable_toReal taoSection7PascalSourcePMF)
          (pmf_summable_toReal (taoSection7PascalSourceListPMF m))
          (fun _ => ENNReal.toReal_nonneg)
          (fun _ => ENNReal.toReal_nonneg)
      have hsum : Summable fun x : ℕ × List ℕ =>
          (taoSection7PascalSourcePMF x.1).toReal *
            taoSection7SourceFThreeFactor N xi j s x.1 *
            ((taoSection7PascalSourceListPMF m x.2).toReal *
              taoSection7FactorProductFrom
                (taoSection7SourceFThreeFactor N xi)
                (j + 1) (s + x.1) x.2) := by
        refine Summable.of_norm_bounded hmass ?_
        intro x
        have hF0 := taoSection7SourceFThreeFactor_nonneg N xi j s x.1
        have hF1 := taoSection7SourceFThreeFactor_le_one N xi j s x.1
        have hP0 := taoSection7FactorProductFrom_nonneg
          (taoSection7SourceFThreeFactor_nonneg N xi)
          (j + 1) (s + x.1) x.2
        have hP1 := taoSection7FactorProductFrom_le_one
          (taoSection7SourceFThreeFactor_nonneg N xi)
          (taoSection7SourceFThreeFactor_le_one N xi)
          (j + 1) (s + x.1) x.2
        have hp0 : 0 ≤ (taoSection7PascalSourcePMF x.1).toReal :=
          ENNReal.toReal_nonneg
        have hq0 :
            0 ≤ (taoSection7PascalSourceListPMF m x.2).toReal :=
          ENNReal.toReal_nonneg
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        calc
          (taoSection7PascalSourcePMF x.1).toReal *
                taoSection7SourceFThreeFactor N xi j s x.1 *
              ((taoSection7PascalSourceListPMF m x.2).toReal *
                taoSection7FactorProductFrom
                  (taoSection7SourceFThreeFactor N xi)
                  (j + 1) (s + x.1) x.2) ≤
              (taoSection7PascalSourcePMF x.1).toReal * 1 *
                ((taoSection7PascalSourceListPMF m x.2).toReal * 1) := by
            gcongr
          _ = (taoSection7PascalSourcePMF x.1).toReal *
                (taoSection7PascalSourceListPMF m x.2).toReal := by ring
      have hfiber : ∀ b : ℕ, Summable fun bs : List ℕ =>
          (taoSection7PascalSourcePMF b).toReal *
            taoSection7SourceFThreeFactor N xi j s b *
            ((taoSection7PascalSourceListPMF m bs).toReal *
              taoSection7FactorProductFrom
                (taoSection7SourceFThreeFactor N xi)
                (j + 1) (s + b) bs) := by
        intro b
        exact (taoSection7PairSourceEnvelope_summable
          N xi m (j + 1) (s + b)).mul_left
            ((taoSection7PascalSourcePMF b).toReal *
              taoSection7SourceFThreeFactor N xi j s b)
      rw [Summable.tsum_prod' hsum hfiber]
      apply tsum_congr
      intro b
      dsimp only
      rw [tsum_mul_left]

private theorem value_add_two_eq_pair_tsum
    (N : ℕ) (xi : ZMod (3 ^ N)) (k : ℕ) (j : ℕ+) (s : ℕ) :
    value S N xi (k + 2) j s =
      ∑' a : ℕ+ × ℕ+,
        ((taoSection7Geom2PairPMF a).toReal : ℂ) *
          taoSection7PairPhase N xi
            (taoSection7PairX N j
              (Int.ofNat (s + (a.1 : ℕ) + (a.2 : ℕ)))) a.2 *
          value S N xi k
            ⟨(j : ℕ) + 1, by omega⟩
            (s + (a.1 : ℕ) + (a.2 : ℕ)) := by
  unfold value
  have hnil :
      ((geom2PNatListPMF (k + 2) []).toReal : ℂ) *
          masked S N xi j s [] = 0 := by
    rw [show k + 2 = (k + 1) + 1 by omega,
      geom2PNatListPMF_succ_apply_nil]
    simp
  have hsingle : ∀ a : ℕ+,
      ((geom2PNatListPMF (k + 2) [a]).toReal : ℂ) *
          masked S N xi j s [a] = 0 := by
    intro a
    rw [show k + 2 = (k + 1) + 1 by omega,
      geom2PNatListPMF_succ_apply_cons,
      geom2PNatListPMF_succ_apply_nil]
    simp
  calc
    (∑' as : List ℕ+,
        ((geom2PNatListPMF (k + 2) as).toReal : ℂ) *
          masked S N xi j s as) =
        ∑' x : (ℕ+ × ℕ+) × List ℕ+,
          ((geom2PNatListPMF (k + 2)
            (x.1.1 :: x.1.2 :: x.2)).toReal : ℂ) *
            masked S N xi j s
              (x.1.1 :: x.1.2 :: x.2) := by
      exact tsum_list_eq_tsum_twoCons_of_nil_singleton_zero _ hnil hsingle
    _ = ∑' x : (ℕ+ × ℕ+) × List ℕ+,
          ((taoSection7Geom2PairPMF x.1).toReal : ℂ) *
            taoSection7PairPhase N xi
              (taoSection7PairX N j
                (Int.ofNat
                  (s + (x.1.1 : ℕ) + (x.1.2 : ℕ)))) x.1.2 *
            (((geom2PNatListPMF k x.2).toReal : ℂ) *
              masked S N xi
                ⟨(j : ℕ) + 1, by omega⟩
                (s + (x.1.1 : ℕ) + (x.1.2 : ℕ)) x.2) := by
      apply tsum_congr
      rintro ⟨⟨a₁, a₂⟩, tail⟩
      rw [show k + 2 = (k + 1) + 1 by omega,
        geom2PNatListPMF_succ_apply_cons,
        geom2PNatListPMF_succ_apply_cons,
        ENNReal.toReal_mul, ENNReal.toReal_mul,
        masked_pair]
      rw [taoSection7Geom2PairPMF_apply_toReal]
      unfold geom2PNatPairMass
      push_cast
      ring
    _ = ∑' a : ℕ+ × ℕ+,
          ((taoSection7Geom2PairPMF a).toReal : ℂ) *
            taoSection7PairPhase N xi
              (taoSection7PairX N j
                (Int.ofNat (s + (a.1 : ℕ) + (a.2 : ℕ)))) a.2 *
            (∑' tail : List ℕ+,
              ((geom2PNatListPMF k tail).toReal : ℂ) *
                masked S N xi
                  ⟨(j : ℕ) + 1, by omega⟩
                  (s + (a.1 : ℕ) + (a.2 : ℕ)) tail) := by
      have hmass : Summable fun x : (ℕ+ × ℕ+) × List ℕ+ =>
          (taoSection7Geom2PairPMF x.1).toReal *
            (geom2PNatListPMF k x.2).toReal :=
        Summable.mul_of_nonneg
          (f := fun a : ℕ+ × ℕ+ =>
            (taoSection7Geom2PairPMF a).toReal)
          (g := fun tail : List ℕ+ =>
            (geom2PNatListPMF k tail).toReal)
          (pmf_summable_toReal taoSection7Geom2PairPMF)
          (pmf_summable_toReal (geom2PNatListPMF k))
          (fun _ => ENNReal.toReal_nonneg)
          (fun _ => ENNReal.toReal_nonneg)
      have hsum : Summable fun x : (ℕ+ × ℕ+) × List ℕ+ =>
          ((taoSection7Geom2PairPMF x.1).toReal : ℂ) *
            taoSection7PairPhase N xi
              (taoSection7PairX N j
                (Int.ofNat
                  (s + (x.1.1 : ℕ) + (x.1.2 : ℕ)))) x.1.2 *
            (((geom2PNatListPMF k x.2).toReal : ℂ) *
              masked S N xi
                ⟨(j : ℕ) + 1, by omega⟩
                (s + (x.1.1 : ℕ) + (x.1.2 : ℕ)) x.2) := by
        refine Summable.of_norm_bounded hmass ?_
        intro x
        rw [norm_mul, norm_mul, norm_mul]
        have hphase : ‖taoSection7PairPhase N xi
            (taoSection7PairX N j
              (Int.ofNat (s + (x.1.1 : ℕ) + (x.1.2 : ℕ)))) x.1.2‖ = 1 := by
          unfold taoSection7PairPhase
          exact norm_taoForwardDFTKernel_eq_one _ _
        rw [hphase]
        unfold masked
        split <;> simp [norm_taoSection7PairExpansionFrom_eq_one]
        positivity
      have hfiber : ∀ a : ℕ+ × ℕ+,
          Summable fun tail : List ℕ+ =>
            ((taoSection7Geom2PairPMF a).toReal : ℂ) *
              taoSection7PairPhase N xi
                (taoSection7PairX N j
                  (Int.ofNat (s + (a.1 : ℕ) + (a.2 : ℕ)))) a.2 *
              (((geom2PNatListPMF k tail).toReal : ℂ) *
                masked S N xi
                  ⟨(j : ℕ) + 1, by omega⟩
                  (s + (a.1 : ℕ) + (a.2 : ℕ)) tail) := by
        intro a
        exact (value_summable S N xi k
          ⟨(j : ℕ) + 1, by omega⟩
          (s + (a.1 : ℕ) + (a.2 : ℕ))).mul_left
            (((taoSection7Geom2PairPMF a).toReal : ℂ) *
              taoSection7PairPhase N xi
                (taoSection7PairX N j
                  (Int.ofNat (s + (a.1 : ℕ) + (a.2 : ℕ)))) a.2)
      rw [Summable.tsum_prod' hsum hfiber]
      apply tsum_congr
      intro a
      dsimp only
      rw [tsum_mul_left]

private theorem taoSection7Pair_tsum_eq_fiber_tsum
    (N : ℕ) (xi : ZMod (3 ^ N)) (j : ℕ+) (s : ℕ)
    (G : ℕ → ℂ) (hG : ∀ b, ‖G b‖ ≤ 1) :
    (∑' a : ℕ+ × ℕ+,
        ((taoSection7Geom2PairPMF a).toReal : ℂ) *
          taoSection7PairPhase N xi
            (taoSection7PairX N j
              (Int.ofNat (s + (a.1 : ℕ) + (a.2 : ℕ)))) a.2 *
          G ((a.1 : ℕ) + (a.2 : ℕ))) =
      ∑' b : ℕ,
        taoSection7PairFiberCharacterMass N xi
          (taoSection7PairX N j (Int.ofNat (s + b))) b * G b := by
  classical
  let F : ℕ → (ℕ+ × ℕ+) → ℂ := fun b a =>
    if b = (a.1 : ℕ) + (a.2 : ℕ) then
      ((taoSection7Geom2PairPMF a).toReal : ℂ) *
        taoSection7PairPhase N xi
          (taoSection7PairX N j (Int.ofNat (s + b))) a.2 * G b
    else
      0
  let M : ℕ × (ℕ+ × ℕ+) → ℝ := fun x =>
    if x.1 = (x.2.1 : ℕ) + (x.2.2 : ℕ) then
      (taoSection7Geom2PairPMF x.2).toReal
    else
      0
  have hM : Summable M := by
    rw [summable_prod_of_nonneg (by
      intro x
      simp only [M]
      split <;> positivity)]
    constructor
    · intro b
      refine Summable.of_norm_bounded
        (pmf_summable_toReal taoSection7Geom2PairPMF) ?_
      intro a
      simp only [M]
      by_cases h : b = (a.1 : ℕ) + (a.2 : ℕ) <;>
        simp [h, ENNReal.toReal_nonneg]
    · have hmap := pmf_summable_toReal
        (taoSection7Geom2PairPMF.map
          (fun a => (a.1 : ℕ) + (a.2 : ℕ)))
      refine hmap.congr ?_
      intro b
      rw [pmf_map_apply_toReal_tsum]
  have hF : Summable (Function.uncurry F) := by
    refine Summable.of_norm_bounded hM ?_
    rintro ⟨b, a⟩
    simp only [Function.uncurry_apply_pair, F, M]
    by_cases h : b = (a.1 : ℕ) + (a.2 : ℕ)
    · rw [if_pos h, if_pos h, norm_mul, norm_mul]
      have hphase : ‖taoSection7PairPhase N xi
          (taoSection7PairX N j (Int.ofNat (s + b))) a.2‖ = 1 := by
        unfold taoSection7PairPhase
        exact norm_taoForwardDFTKernel_eq_one _ _
      rw [hphase, mul_one]
      simpa [ENNReal.toReal_nonneg] using
        mul_le_of_le_one_right
          (show 0 ≤ (taoSection7Geom2PairPMF a).toReal from
            ENNReal.toReal_nonneg) (hG b)
    · simp [h]
  have hrow : ∀ b, Summable (F b) := by
    intro b
    refine Summable.of_norm_bounded
      (pmf_summable_toReal taoSection7Geom2PairPMF) ?_
    intro a
    simp only [F]
    by_cases h : b = (a.1 : ℕ) + (a.2 : ℕ)
    · rw [if_pos h, norm_mul, norm_mul]
      have hphase : ‖taoSection7PairPhase N xi
          (taoSection7PairX N j (Int.ofNat (s + b))) a.2‖ = 1 := by
        unfold taoSection7PairPhase
        exact norm_taoForwardDFTKernel_eq_one _ _
      rw [hphase, mul_one]
      simpa [ENNReal.toReal_nonneg] using
        mul_le_of_le_one_right
          (show 0 ≤ (taoSection7Geom2PairPMF a).toReal from
            ENNReal.toReal_nonneg) (hG b)
    · simp [h]
  have hcol : ∀ a : ℕ+ × ℕ+, Summable fun b => F b a := by
    intro a
    refine summable_of_ne_finset_zero
      (s := {(a.1 : ℕ) + (a.2 : ℕ)}) ?_
    intro b hb
    simp only [Finset.mem_singleton] at hb
    simp [F, hb]
  calc
    (∑' a : ℕ+ × ℕ+,
        ((taoSection7Geom2PairPMF a).toReal : ℂ) *
          taoSection7PairPhase N xi
            (taoSection7PairX N j
              (Int.ofNat (s + (a.1 : ℕ) + (a.2 : ℕ)))) a.2 *
          G ((a.1 : ℕ) + (a.2 : ℕ))) =
        ∑' a : ℕ+ × ℕ+, ∑' b : ℕ, F b a := by
      apply tsum_congr
      intro a
      rw [tsum_eq_single ((a.1 : ℕ) + (a.2 : ℕ))]
      · simp [F, add_assoc]
      · intro b hb
        simp [F, hb]
    _ = ∑' b : ℕ, ∑' a : ℕ+ × ℕ+, F b a := by
      exact hF.tsum_comm' hrow hcol
    _ = ∑' b : ℕ,
        taoSection7PairFiberCharacterMass N xi
          (taoSection7PairX N j (Int.ofNat (s + b))) b * G b := by
      apply tsum_congr
      intro b
      unfold taoSection7PairFiberCharacterMass
      symm
      rw [← tsum_mul_right]
      apply tsum_congr
      intro a
      by_cases h : (a.1 : ℕ) + (a.2 : ℕ) = b
      · have h' : b = (a.1 : ℕ) + (a.2 : ℕ) := h.symm
        simp only [F]
        rw [if_pos h, if_pos h']
      · have h' : ¬b = (a.1 : ℕ) + (a.2 : ℕ) := by omega
        simp only [F]
        rw [if_neg h, if_neg h']
        simp

private theorem value_add_two_eq_fiber_tsum
    (N : ℕ) (xi : ZMod (3 ^ N)) (k : ℕ) (j : ℕ+) (s : ℕ) :
    value S N xi (k + 2) j s =
      ∑' b : ℕ,
        taoSection7PairFiberCharacterMass N xi
            (taoSection7PairX N j (Int.ofNat (s + b))) b *
          value S N xi k
            ⟨(j : ℕ) + 1, by omega⟩ (s + b) := by
  rw [value_add_two_eq_pair_tsum]
  simpa [add_assoc] using
    taoSection7Pair_tsum_eq_fiber_tsum N xi j s
      (fun b => value S N xi k
        ⟨(j : ℕ) + 1, by omega⟩ (s + b))
      (fun b => norm_value_le_one S N xi k ⟨(j : ℕ) + 1, by omega⟩ (s + b))

private theorem taoSection7PairSourceEnvelope_nonneg
    (N : ℕ) (xi : ZMod (3 ^ N)) (m j s : ℕ) :
    0 ≤ taoSection7PairSourceEnvelope N xi m j s := by
  unfold taoSection7PairSourceEnvelope
  exact tsum_nonneg fun bs => mul_nonneg ENNReal.toReal_nonneg
    (taoSection7FactorProductFrom_nonneg
      (taoSection7SourceFThreeFactor_nonneg N xi) j s bs)

private theorem taoSection7PairSourceEnvelope_le_one
    (N : ℕ) (xi : ZMod (3 ^ N)) (m j s : ℕ) :
    taoSection7PairSourceEnvelope N xi m j s ≤ 1 := by
  unfold taoSection7PairSourceEnvelope
  calc
    (∑' bs : List ℕ,
        (taoSection7PascalSourceListPMF m bs).toReal *
          taoSection7FactorProductFrom
            (taoSection7SourceFThreeFactor N xi) j s bs) ≤
        ∑' bs : List ℕ,
          (taoSection7PascalSourceListPMF m bs).toReal := by
      exact (taoSection7PairSourceEnvelope_summable N xi m j s).tsum_le_tsum
        (fun bs => mul_le_of_le_one_right ENNReal.toReal_nonneg
          (taoSection7FactorProductFrom_le_one
            (taoSection7SourceFThreeFactor_nonneg N xi)
            (taoSection7SourceFThreeFactor_le_one N xi) j s bs))
        (pmf_summable_toReal (taoSection7PascalSourceListPMF m))
    _ = 1 := pmf_tsum_toReal_eq_one _

private theorem taoSection7PairSourceEnvelope_zero
    (N : ℕ) (xi : ZMod (3 ^ N)) (j s : ℕ) :
    taoSection7PairSourceEnvelope N xi 0 j s = 1 := by
  unfold taoSection7PairSourceEnvelope
  rw [tsum_eq_single ([] : List ℕ)]
  · simp [taoSection7PascalSourceListPMF,
      taoSection7FactorProductFrom]
  · intro bs hbs
    simp [taoSection7PascalSourceListPMF, hbs]

/- End of the adapted recurrence lemmas. -/

private theorem group_bound {α : Type*} (A : Finset ℕ) (f : ℕ → α → ℂ)
    (R : α → ℝ) (s : Summable R)
    (p : ∀ i, ∑ S ∈ A, ‖f S i‖ ≤ R i) :
    ∑ S ∈ A, ‖∑' i, f S i‖ ≤ ∑' i, R i := by
  have h : ∀ S ∈ A, Summable (fun i => ‖f S i‖) := fun S hS =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i =>
      (single_le_sum (f:=fun t => ‖f t i‖) (fun _ _ => norm_nonneg _) hS).trans (p i)) s
  apply le_trans (sum_le_sum (s:=A) (fun S hS => norm_tsum_le_tsum_norm (h S hS)))
  rw [←Summable.tsum_finsetSum (f:=fun S i => ‖f S i‖) h]
  exact (Summable.of_nonneg_of_le (fun _ => sum_nonneg fun _ _ => norm_nonneg _)
    p s).tsum_le_tsum p s

theorem total_one (A : Finset ℕ) (N : ℕ) (xi : ZMod (3^N))
    (k : ℕ) (j : ℕ+) (s : ℕ) :
    ∑ S ∈ A, ‖value S N xi k j s‖ ≤ 1 := by
  unfold value
  apply le_trans _ (pmf_tsum_toReal_eq_one (geom2PNatListPMF k)).le
  apply group_bound _ _ _ (pmf_summable_toReal _)
  intro a
  by_cases h : s + taoTupleWeight a ∈ A
  · rw [sum_eq_single_of_mem _ h]
    · simp [masked,norm_taoSection7PairExpansionFrom_eq_one]
    intro S _ e
    simp [masked,Ne.symm e]
  · rw [sum_eq_zero]
    · exact ENNReal.toReal_nonneg
    intro S hS
    have e : s + taoTupleWeight a ≠ S := fun t => h (t.symm ▸ hS)
    simp [masked,e]

theorem total_envelope (A : Finset ℕ) (N : ℕ) (xi : ZMod (3^N))
    (k : ℕ) (j : ℕ+) (s : ℕ) :
    ∑ S ∈ A, ‖value S N xi k j s‖ ≤
      taoSection7PairSourceEnvelope N xi (k/2) (j : ℕ) s := by
  induction k using Nat.twoStepInduction generalizing j s with
  | zero =>
    rw [taoSection7PairSourceEnvelope_zero]
    exact total_one ..
  | one =>
    rw [taoSection7PairSourceEnvelope_zero]
    exact total_one ..
  | more k ih _ =>
    simp_rw [value_add_two_eq_fiber_tsum]
    rw [show (k+2)/2=k/2+1 by omega,taoSection7PairSourceEnvelope_succ]
    apply group_bound
    · refine Summable.of_norm_bounded (pmf_summable_toReal taoSection7PascalSourcePMF) ?_
      intro b
      have a := taoSection7SourceFThreeFactor_nonneg N xi (j:ℕ) s b
      have c := taoSection7SourceFThreeFactor_le_one N xi (j:ℕ) s b
      have d := taoSection7PairSourceEnvelope_nonneg N xi (k/2) ((j:ℕ)+1) (s+b)
      have e := taoSection7PairSourceEnvelope_le_one N xi (k/2) ((j:ℕ)+1) (s+b)
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_right (by positivity) e).trans
        (mul_le_of_le_one_right ENNReal.toReal_nonneg c)
    intro b
    simp_rw [norm_mul]
    rw [←mul_sum]
    exact mul_le_mul (norm_taoSection7PairFiberCharacterMass_le_sourceFactor N xi j s b)
      (ih ⟨(j:ℕ)+1,by omega⟩ (s+b)) (sum_nonneg fun _ _ => norm_nonneg _)
      (mul_nonneg ENNReal.toReal_nonneg (taoSection7SourceFThreeFactor_nonneg N xi (j:ℕ) s b))

theorem pascalSum (A : Finset ℕ) (n : ℕ) (xi : ZMod (3^n)) :
    ∑ S ∈ A, ‖coeff S n xi‖ ≤ taoSection7PairSourceEnvelope n xi (n/2) 1 0 := by
  have e (S : ℕ) : coeff S n xi=value S n xi n 1 0 := by
    unfold coeff value
    apply tsum_congr
    intro as
    simp only [masked,zero_add]
    by_cases hlen : as.length = n
    · rw [taoSection7CharacterTerm_eq_pairExpansionFrom n xi as hlen]
    · rw [geom2PNatListPMF_apply_eq_zero_of_length_ne n as hlen]
      simp
  simp_rw [e]
  exact total_envelope A n xi n 1 0

theorem decaySum (A : Finset ℕ) (n : ℕ) (hn : 1 ≤ n)
    (xi : ZMod (3^n)) (hxi : zmodThreePrimitive n xi) :
    ∑ S ∈ A, ‖coeff S n xi‖ ≤ (explicitRenewalPrimitiveCoefficient : ℝ)/(n:ℝ)^6409 :=
  (pascalSum A n xi).trans (numerical n hn xi hxi)

theorem summableNorm (n : ℕ) (xi : ZMod (3^n)) :
    Summable (fun S => ‖coeff S n xi‖) := by
  exact summable_of_sum_le (fun _ => norm_nonneg _) (fun A => pascalSum A n xi)

theorem pascalTsum (n : ℕ) (xi : ZMod (3^n)) :
    ∑' S : ℕ, ‖coeff S n xi‖ ≤ taoSection7PairSourceEnvelope n xi (n/2) 1 0 :=
  Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) (fun A => pascalSum A n xi)

theorem decayTsum (n : ℕ) (hn : 1 ≤ n) (xi : ZMod (3^n)) (hxi : zmodThreePrimitive n xi) :
    ∑' S : ℕ, ‖coeff S n xi‖ ≤ (explicitRenewalPrimitiveCoefficient : ℝ)/(n:ℝ)^6409 :=
  (pascalTsum n xi).trans (numerical n hn xi hxi)

#print axioms total_envelope
#print axioms decaySum
#print axioms summableNorm
#print axioms decayTsum

theorem weighted (n : ℕ) (hn : 1 ≤ n) (xi : ZMod (3^n)) (hxi : zmodThreePrimitive n xi)
    {f : ℕ → ℂ} (hf : ∀ S, ‖f S‖ ≤ 1) :
    Summable (fun S => f S * coeff S n xi) ∧
    ‖∑' S : ℕ, f S * coeff S n xi‖ ≤ (explicitRenewalPrimitiveCoefficient : ℝ)/(n:ℝ)^6409 := by
  have h (S : ℕ) : ‖f S * coeff S n xi‖ ≤ ‖coeff S n xi‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hf S)
  have q := Summable.of_norm_bounded (summableNorm n xi) h
  exact ⟨q,(norm_tsum_le_tsum_norm q.norm).trans
    ((q.norm.tsum_le_tsum h (summableNorm n xi)).trans (decayTsum n hn xi hxi))⟩

#print axioms weighted
end FixedPascal
