import ForestBranchResult

namespace ForestTriTreeWeight
open Finset

def full (W : Finset ℕ) (j q : ℕ) : Prop :=
  ∀ d<3,∃ w∈W,w%3^(j+1)=q%3^j+3^j*d

instance fullDec (W : Finset ℕ) (j q : ℕ) : Decidable (full W j q) := by
  unfold full
  infer_instance

theorem step (W : Finset ℕ) (j : ℕ) (f : ℕ→ℕ) :
    (∑ v∈W.image (fun w=>w%3^(j+1)), f (v%3^j)*(if full W j v then 2 else 3)) ≤
      6*∑ u∈W.image (fun w=>w%3^j), f u := by
  let V := W.image (fun w=>w%3^(j+1))
  let U := W.image (fun w=>w%3^j)
  let A := fun u => V.filter fun v => v%3^j=u
  have cover : V⊆U.biUnion A := by
    intro v H
    obtain ⟨w,I,rfl⟩ := mem_image.mp H
    exact mem_biUnion.mpr ⟨w%3^j,mem_image.mpr ⟨w,I,rfl⟩,
      mem_filter.mpr ⟨H,Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 (Nat.le_succ j))⟩⟩
  apply (sum_le_sum_of_subset_of_nonneg cover (fun _ _ _ => Nat.zero_le _)).trans
  rw [sum_biUnion (by
    intro i _ k _ ne
    exact disjoint_left.mpr fun _ I J => ne ((mem_filter.mp I).2.symm.trans (mem_filter.mp J).2)),
    mul_sum]
  apply sum_le_sum
  intro u I
  have lt : u<3^j := by
    obtain ⟨w,_,rfl⟩ := mem_image.mp I
    exact Nat.mod_lt _ (by positivity)
  have sub : A u⊆(range 3).image (fun d => u+3^j*d) := by
    intro v H
    obtain ⟨m,e⟩ := mem_filter.mp H
    have b : v<3^(j+1) := by
      obtain ⟨w,_,rfl⟩ := mem_image.mp m
      exact Nat.mod_lt _ (by positivity)
    refine mem_image.mpr ⟨v/3^j,mem_range.mpr ?_,?_⟩
    · exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rwa [mul_comm,←pow_succ])
    · rw [←e,Nat.mod_add_div]
  have eq (v) (H : v∈A u) : f (v%3^j)*(if full W j v then 2 else 3) =
      f u*(if full W j u then 2 else 3) := by
    have g : full W j v ↔ full W j u := by
      unfold full
      rw [(mem_filter.mp H).2,Nat.mod_eq_of_lt lt]
    rw [(mem_filter.mp H).2,if_congr g rfl rfl]
  rw [sum_congr rfl eq,sum_const,smul_eq_mul]
  have b := card_image_le (f:=fun d => u+3^j*d) (s:=range 3)
  rw [card_range] at b
  have c := (card_le_card sub).trans b
  split
  · exact (Nat.mul_le_mul_right _ c).trans (by omega)
  next g =>
    have d : (A u).card≤2 := by
      by_contra! l
      apply g
      intro d D
      have a : u+3^j*d∈A u := by
        rw [eq_of_subset_of_card_le sub (b.trans l)]
        exact mem_image.mpr ⟨d,mem_range.mpr D,rfl⟩
      rw [Nat.mod_eq_of_lt lt]
      exact mem_image.mp (mem_filter.mp a).1
    exact (Nat.mul_le_mul_right _ d).trans (by omega)

open Lean in
run_cmd do
  let n := `ForestTriTreeWeight.step
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Quot.sound,`Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestTriTreeWeight.full,`Finset.sum_biUnion,`Finset.eq_of_subset_of_card_le] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestTriTreeWeight
