import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
open Finset Submodule Module
namespace RankAudit
open scoped Classical

/-- Valuation representation of the multiplicative rank of positive integers. -/
def vec (x : ℕ) : ℕ → ℚ := fun p => x.factorization p
def core (x : ℕ) : ℕ := x / 3 ^ x.factorization 3
def cores (T : Finset ℕ) : Finset ℕ := T.image core
def mRank (T : Finset ℕ) : ℕ :=
  finrank ℚ (span ℚ (Set.range (fun i : T => vec i.val)))
def Pos (T : Finset ℕ) : Prop := ∀ x ∈ T, 0 < x
def large (P : ℕ) (T : Finset ℕ) : Finset ℕ :=
  T.filter fun x => ∃ p : ℕ, p.Prime ∧ P < p ∧ p ∣ x
def smooth (P : ℕ) (T : Finset ℕ) : Finset ℕ := T \ large P T
def Sep (P : ℕ) (T : Finset ℕ) : Prop :=
  ∀ x ∈ T, ∀ z ∈ T, ∀ p : ℕ, p.Prime → P < p → p ∣ x → p ∣ z → core x = core z

theorem core_of_unit {x : ℕ} (h : ¬3 ∣ x) : core x = x := by
  simp [core, Nat.factorization_eq_zero_of_not_dvd h]
theorem core_three (x : ℕ) : core (3*x) = core x := by
  unfold core
  rw [Nat.ordCompl_mul, Nat.prime_three.factorization_self]
  simp

theorem split_vec {x : ℕ} (hx : 0 < x) :
    vec x = ((x.factorization 3 : ℕ) : ℚ) • vec 3 + vec (core x) := by
  have e : 3 ^ x.factorization 3 * core x = x := Nat.ordProj_mul_ordCompl_eq_self x 3
  have nz : core x ≠ 0 := (Nat.ordCompl_pos 3 hx.ne').ne'
  have a := Nat.factorization_mul (a := 3 ^ x.factorization 3) (by positivity) nz
  rw [e, Nat.factorization_pow] at a
  funext p
  simp only [vec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  conv_lhs => rw [a]
  simp

theorem upper (T : Finset ℕ) (h : Pos T) : mRank T ≤ (cores T).card + 1 := by
  let B := insert 3 (cores T)
  let U := Set.range (fun i : B => vec i.val)
  have mem (x : ℕ) (hx : x ∈ B) : vec x ∈ span ℚ U := by
    exact subset_span ⟨⟨x,hx⟩, rfl⟩
  have sub : span ℚ (Set.range (fun i : T => vec i.val)) ≤ span ℚ U := by
    refine span_le.mpr ?_
    rintro _ ⟨⟨x,hx⟩,rfl⟩
    change vec x ∈ span ℚ U
    rw [split_vec (h x hx)]
    exact add_mem (smul_mem _ _ (mem 3 (mem_insert_self _ _)))
      (mem _ (mem_insert_of_mem (mem_image_of_mem core hx)))
  letI : Module.Finite ℚ (span ℚ U) := Module.Finite.span_of_finite ℚ (Set.finite_range _)
  have c := finrank_mono sub
  have z : finrank ℚ (span ℚ U) ≤ B.card := by
    simpa [U] using finrank_range_le_card (R := ℚ) (fun i : B => vec i.val)
  exact (c.trans z).trans (card_insert_le _ _)

theorem independent {ι : Type} [Fintype ι] (f : ι → ℕ)
    (h : ∀ i, f i ≠ 0)
    (hp : ∀ i, ∃ p : ℕ, p.Prime ∧ p ∣ f i ∧ ∀ j, p ∣ f j → j = i) :
    LinearIndependent ℚ (fun i => vec (f i)) := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro g hg i
  obtain ⟨p,hp',hd,hu⟩ := hp i
  have e := congrFun hg p
  simp only [sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e
  rw [sum_eq_single i] at e
  · have nz : vec (f i) p ≠ 0 := by
      unfold vec
      exact_mod_cast (Nat.ne_of_gt (show 0 < (f i).factorization p from (hp'.dvd_iff_one_le_factorization (h i)).mp hd))
    exact (mul_eq_zero.mp e).resolve_right nz
  · intro j _ hji
    have nd : ¬ p ∣ f j := fun hdj => hji (hu j hdj)
    simp [vec, Nat.factorization_eq_zero_of_not_dvd nd]
  · simp

theorem lower (T : Finset ℕ) (P : ℕ) (h : Pos T) (sep : Sep P T) :
    (cores (large P T)).card ≤ mRank T := by
  let Q := cores (large P T)
  have ex (i : Q) : ∃ x ∈ large P T, core x = i.val := mem_image.mp i.property
  choose f hf he using ex
  have m (i : Q) : f i ∈ T := (mem_filter.mp (hf i)).1
  have li : LinearIndependent ℚ (fun i => vec (f i)) := by
    refine independent f (fun i => (h _ (m i)).ne') ?_
    intro i
    obtain ⟨p,hp,hP,hd⟩ := (mem_filter.mp (hf i)).2
    refine ⟨p,hp,hd,?_⟩
    intro j hj
    exact Subtype.ext ((he j).symm.trans ((sep _ (m j) _ (m i) p hp hP hj hd).trans (he i)))
  have sub : Set.range (fun i => vec (f i)) ⊆ Set.range (fun i : T => vec i.val) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨f i, m i⟩,rfl⟩
  letI : Module.Finite ℚ (span ℚ (Set.range (fun i : T => vec i.val))) :=
    Module.Finite.span_of_finite ℚ (Set.finite_range _)
  have c := finrank_mono (span_mono (R := ℚ) sub)
  rw [finrank_span_eq_card li, Fintype.card_coe] at c
  exact c

theorem rankSandwich (T : Finset ℕ) (P : ℕ) (h : Pos T) (sep : Sep P T) :
    (cores T).card ≤ mRank T + (smooth P T).card ∧
    mRank T ≤ (cores T).card + 1 := by
  refine ⟨?_,upper T h⟩
  have inc : cores T ⊆ cores (large P T) ∪ cores (smooth P T) := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    by_cases m : x ∈ large P T
    · exact mem_union_left _ (mem_image_of_mem core m)
    · exact mem_union_right _ (mem_image_of_mem core (mem_sdiff.mpr ⟨hx,m⟩))
  exact ((card_le_card inc).trans (card_union_le _ _)).trans
    (Nat.add_le_add (lower T P h sep) (card_image_le (f := core) (s := smooth P T)))

#print axioms independent
#print axioms rankSandwich
end RankAudit
