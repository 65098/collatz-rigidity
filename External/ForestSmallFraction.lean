import ForestSmallPrefix
import GuardMassReduce
import GuardPeelHeight
import ForestLiveFloor
import ForestDepthRate

namespace ForestSmallFraction
open GuardSourceTower GuardMassReduce ForestLiveRate Finset Classical
variable (P : ℕ → Finset ℕ)

noncomputable def fraction (j : ℕ) : ℝ := ((P j).card:ℝ)/(livePool j).card

theorem exactMass (j : ℕ) : mass P j = fraction P j * mass livePool j := by
  have z : (livePool j).card ≠ 0 := by
    intro h
    have := ForestLiveFloor.bound j
    norm_num [mass,h] at this
  unfold fraction mass
  field_simp

theorem forward (p : Small P) :
    ∀ ε : ℝ, 0<ε → ∃ B : ℝ, 0≤B ∧ ∀ q : ℕ,
      ∑ j∈range (q^2), fraction P j ≤ B+ε*q^2 := by
  intro ε e
  obtain ⟨B,b,h⟩ := p (ε/16) (by positivity)
  refine ⟨32*B^2/ε,by positivity,fun q => ?_⟩
  have l : ∑ j∈range (q^2), fraction P j ≤ 8*q*(B+ε/16*q) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (h q _ (card_range _).le) (by positivity))
    rw [mul_sum]
    apply sum_le_sum
    intro j m
    have s : 1+(j.sqrt:ℝ) ≤ q := by
      have t : j.sqrt < q := Nat.sqrt_lt.mpr (by rw [← pow_two]; exact mem_range.mp m)
      exact_mod_cast (by omega : 1+j.sqrt≤q)
    have a := mul_le_mul_of_nonneg_right (ForestLiveFloor.bound j)
      (by unfold fraction; positivity : 0≤fraction P j)
    rw [exactMass P j]
    apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s
      (by norm_num : (0:ℝ)≤8)) (by unfold fraction mass; positivity))
    linarith only [a]
  apply l.trans
  rw [← sub_le_iff_le_add,le_div_iff₀ e]
  nlinarith only [sq_nonneg (ε*q-8*B)]

theorem reversePrefix (s : ∀ j, P j ⊆ DepthPool.pool j)
    (p : ∀ ε : ℝ, 0<ε → ∃ B : ℝ, 0≤B ∧ ∀ q : ℕ,
      ∑ j∈range (q^2), fraction P j ≤ B+ε*q^2) :
    ∀ ε : ℝ, 0<ε → ∃ B : ℝ, 0≤B ∧ ∀ q : ℕ,
      ∑ j∈range (q^2), mass P j ≤ B+ε*q := by
  intro ε e
  obtain ⟨A,a,g⟩ := ForestDepthRate.uniform
  obtain ⟨C,c,h⟩ := ForestLiveRate.bound
  obtain ⟨K,l⟩ := exists_nat_gt (4*A/ε)
  have kp : 0<(K:ℝ) := lt_of_le_of_lt (by positivity) l
  have k : 0<K := by exact_mod_cast kp
  let M := C*K+1
  have mp : 0<M := by unfold M; positivity
  obtain ⟨B,b,u⟩ := p (ε/(2*M)) (by positivity)
  refine ⟨M*B,by positivity,fun q => ?_⟩
  by_cases z : q=0
  · simp [z,mul_nonneg mp.le b]
  have qp : (1:ℝ)≤q := by exact_mod_cast (by omega : 1≤q)
  let n := q/K
  have early : ∑ j∈range (n^2), mass P j ≤ ε/2*q := by
    apply le_trans _ (show A*(2*n) ≤ ε/2*q from ?_)
    · apply le_trans _ (mul_le_mul_of_nonneg_left (GuardPeelHeight.price n) a)
      rw [mul_sum]
      apply sum_le_sum
      intro j _
      simpa [GuardPeelHeight.rent,div_eq_mul_inv] using g P s j
    have v : (K:ℝ)*n≤q := by exact_mod_cast Nat.mul_div_le q K
    have w := (div_lt_iff₀ e).mp l
    linarith only [mul_le_mul_of_nonneg_left v e.le,
      mul_le_mul_of_nonneg_right w.le (Nat.cast_nonneg (α:=ℝ) n)]
  let T := (range (q^2)).filter (fun j => ¬j<n^2)
  have late : (q:ℝ)*(∑ j∈T, mass P j) ≤ M*(B+ε/(2*M)*q^2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (u q) mp.le)
    rw [mul_sum,mul_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show T⊆range (q^2) from filter_subset _ _)
      (fun _ _ _ => by unfold fraction; positivity))
    apply sum_le_sum
    intro j m
    have l1 : n ≤ j.sqrt := Nat.le_sqrt.mpr (by rw [← pow_two];exact le_of_not_gt (mem_filter.mp m).2)
    have l2 : (q:ℝ)≤K*(1+(j.sqrt:ℝ)) := by
      have l3 : q/K < 1+j.sqrt := by change n < _; omega
      exact_mod_cast ((Nat.div_lt_iff_lt_mul k).mp l3).le.trans_eq (mul_comm _ _)
    have f : (q:ℝ)*mass livePool j ≤ M := by
      apply (mul_le_mul_of_nonneg_right l2 (by unfold mass; positivity : 0≤mass livePool j)).trans
      unfold M
      linarith only [mul_le_mul_of_nonneg_left (h j) kp.le]
    rw [exactMass P j,mul_left_comm]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left f
      (by unfold fraction; positivity : 0≤fraction P j)
  have late' : ∑ j∈T, mass P j ≤ M*B+ε/2*q := by
    apply le_of_mul_le_mul_left _ (by linarith : 0<(q:ℝ))
    apply late.trans
    have h1 : M*(ε/(2*M))=ε/2 := by field_simp
    linarith only [mul_le_mul_of_nonneg_right qp (mul_nonneg mp.le b),
      congrArg (fun x : ℝ => x*q^2) h1]
  rw [← sum_filter_add_sum_filter_not _ (fun j => j<n^2)]
  have a1 := (sum_le_sum_of_subset_of_nonneg
    (show (range (q^2)).filter (fun j => j<n^2) ⊆ range (n^2) from
      fun _ m => mem_range.mpr (mem_filter.mp m).2)
    (fun _ _ _ => by unfold mass; positivity)).trans early
  exact (add_le_add a1 late').trans_eq (by ring)

theorem criterion (s : ∀ j, P j ⊆ DepthPool.pool j) :
    Small P ↔ ∀ ε : ℝ, 0<ε → ∃ B : ℝ, 0≤B ∧ ∀ q : ℕ,
      ∑ j∈range (q^2), fraction P j ≤ B+ε*q^2 :=
  ⟨forward P,fun p => (ForestSmallPrefix.iffBound s).mpr (reversePrefix P s p)⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestSmallFraction.exactMass, #[`ForestLiveFloor.bound]),
      (`ForestSmallFraction.forward, #[`ForestSmallFraction.exactMass,`ForestLiveFloor.bound]),
      (`ForestSmallFraction.reversePrefix, #[`ForestLiveRate.bound,`ForestDepthRate.uniform,
        `GuardPeelHeight.price,`ForestSmallFraction.exactMass]),
      (`ForestSmallFraction.criterion, #[`ForestSmallPrefix.iffBound,`ForestSmallFraction.forward,
        `ForestSmallFraction.reversePrefix])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestSmallFraction
