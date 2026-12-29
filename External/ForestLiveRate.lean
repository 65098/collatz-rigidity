import ForestDepthRate

namespace ForestLiveRate
open Classical GuardWalkWeight GuardWalkVolume StripStopping GuardSourceTower Finset IslandPortReturn

noncomputable def livePool (j : ℕ) :=
  (range (2^(j+1))).filter (SummitResidue.Bad (j+1))

theorem split {i j : ℕ} (l : i≤j) :
    mass livePool j =
    (∑ x∈range (2^(i+1)), ((fiber livePool i x j).card:ℝ)/2^(j-i)) / (2:ℝ)^(i+1) := by
  have z : (livePool j).card =
      ∑ x∈range (2^(i+1)), (fiber livePool i x j).card :=
    Finset.card_eq_sum_card_fiberwise (f:=fun y => y%2^(i+1))
      (fun _ _ => mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)))
  unfold mass
  rw [← sum_div,← Nat.cast_sum,← z,div_div,← pow_add,show j-i+(i+1)=j+1 by omega]

theorem cap {i j : ℕ} (l : i≤j) (x : ℕ) :
    ((fiber livePool i x j).card:ℝ)/2^(j-i) ≤ 1 := by
  rw [div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast IslandPortRelative.trivialBound (A:=livePool) (fun _ => filter_subset _ _) l x

theorem inclusion {i j : ℕ} (a : i≤j) (x : ℕ) :
    (fiber livePool i x j).card≤(survivors i x j).card := by
  apply Finset.card_le_card_of_injOn (fun y => y/2^(i+1))
  · intro y v
    obtain ⟨p,q⟩ := Finset.mem_filter.mp v
    have z := Finset.mem_range.mp (Finset.mem_filter.mp p).1
    apply Finset.mem_filter.mpr
    constructor
    · rw [Finset.mem_range,Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← pow_add,
        show j-i+(i+1)=j+1 by omega];exact z
    rw [← q,Nat.mod_add_div,show i+1+(j-i)=j+1 by omega,Nat.mod_eq_of_lt z]
    exact (Finset.mem_filter.mp p).2
  intro y p z q e
  have d := (Finset.mem_filter.mp p).2.trans (Finset.mem_filter.mp q).2.symm
  have u := Nat.mod_add_div y (2^(i+1))
  change y/2^(i+1)=z/2^(i+1) at e
  rw [d,e,Nat.mod_add_div] at u
  exact u.symm

variable (D : ActiveWalk.Budget)

theorem row {i j x : ℕ} (l : i≤j) (m : x<2^(i+1)) (e : x∉StripLaw.except i) :
    ((fiber livePool i x j).card:ℝ)/2^(j-i) ≤
      factor D * fee i x / (1+((j-i).sqrt:ℝ)) := by
  apply le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (ForestLiveRate.inclusion l x)) (by positivity))
  apply (sandwich D m e (j-i)).2.trans
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (GuardWalkRich.pos D).le
  unfold curve fee StripWidths.gap
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem prefixBound {i j : ℕ} (l : i≤j) :
    mass livePool j ≤ mass StripLaw.except i +
      factor D * ((∑ x∈range (2^(i+1)), fee i x)/(2:ℝ)^(i+1)) / (1+((j-i).sqrt:ℝ)) := by
  rw [ForestLiveRate.split l]
  let T := range (2^(i+1))
  have h : (∑ x∈T, ((fiber livePool i x j).card:ℝ)/2^(j-i)) ≤
      ∑ x∈T, ((if x∈StripLaw.except i then (1:ℝ) else 0) +
        factor D*fee i x / (1+((j-i).sqrt:ℝ))) := by
    apply sum_le_sum
    intro x m
    split
    next =>
      apply (ForestLiveRate.cap l x).trans
      have := GuardWalkRich.pos D
      unfold fee
      exact le_add_of_nonneg_right (by positivity)
    next e => simpa using row D l (mem_range.mp m) e
  apply (div_le_div_of_nonneg_right h (by positivity : (0:ℝ)≤2^(i+1))).trans_eq
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one,← sum_div,← mul_sum]
  have e : T.filter (fun x => x∈StripLaw.except i) = StripLaw.except i :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr (filter_subset _ _))
  rw [e]
  unfold mass T
  ring

theorem bound : ∃ C : ℝ, 0≤C ∧ ∀ j : ℕ,
    mass livePool j * (1+(j.sqrt:ℝ)) ≤ C := by
  obtain ⟨D⟩ := ActiveWalk.existsBudget
  obtain ⟨L,b,h⟩ := ForestPrefixMean.bound
  obtain ⟨E,e,f⟩ := ForestPrefixMean.pick
  have pos := GuardWalkRich.pos D
  refine ⟨2*(E+factor D*L),by positivity,fun j => ?_⟩
  obtain ⟨i,l,r⟩ := f (j/2)
  have t := prefixBound D (show i≤j by omega)
  have z := ForestDepthRate.scale l
  have q : 1+(j.sqrt:ℝ) ≤ 2*((↑(j/2:ℕ):ℝ)+1) := by
    have a : 1+j.sqrt ≤ 2*(j/2+1) := by have := Nat.sqrt_le_self j; omega
    exact_mod_cast a
  apply (mul_le_mul_of_nonneg_right t (by positivity : 0≤1+(j.sqrt:ℝ))).trans
  rw [add_mul, mul_add 2 E]
  apply add_le_add
  · have a := mul_le_mul_of_nonneg_left q (by unfold mass; positivity : 0≤mass StripLaw.except i)
    linarith only [a,r]
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have a := mul_le_mul_of_nonneg_left (h i) pos.le
    have c := mul_le_mul_of_nonneg_right a (by positivity : 0≤1+(j.sqrt:ℝ))
    linarith only [c,mul_le_mul_of_nonneg_left z (by positivity : 0≤factor D*L)]

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestLiveRate.split, #[`Finset.card_eq_sum_card_fiberwise]),
      (`ForestLiveRate.cap, #[`IslandPortRelative.trivialBound]),
      (`ForestLiveRate.inclusion, #[`Finset.card_le_card_of_injOn]),
      (`ForestLiveRate.row, #[`ForestLiveRate.inclusion, `GuardWalkVolume.sandwich]),
      (`ForestLiveRate.prefixBound, #[`ForestLiveRate.split, `ForestLiveRate.cap, `ForestLiveRate.row]),
      (`ForestLiveRate.bound, #[`ForestPrefixMean.bound, `ForestPrefixMean.pick, `ForestLiveRate.prefixBound, `ForestDepthRate.scale])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestLiveRate
