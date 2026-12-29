import IslandPortLate
import StripTree

namespace ForestClear
open GuardBloomCost GuardSourceTower
open IslandPortTrim (bill)
open IslandPortDeadline Classical
open GuardBloomWindow GuardBloomRate GuardSourceGrid StripInterval StripScale
open Filter GateTest Clock24 CrossScale

theorem select {N H w Q d : ℕ} (l : M N+reserve+cost (level H) (level H+1)+d*bill w Q<M H) :
    ∃ h, N≤h ∧ h<H ∧ 2^(h+1)<(h+1)^2*(forest H w Q d h).card := by
  by_contra! b
  let S := forest H w Q d
  have t : total S H≤M N+reserve := by
    let g := fun h => if h<N then mass DepthPool.pool h else 0
    have f (h) (p : h∈Finset.range H) : mass S h ≤ g h + rent h := by
      by_cases q : h<N
      · apply le_add_of_le_of_nonneg _ (by unfold rent;positivity)
        unfold g;rw [if_pos q];unfold mass
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card
          (show S h ⊆ DepthPool.pool h from fun _ z => (inside z).2))) (by positivity)
      unfold g;rw [if_neg q,zero_add]
      unfold mass rent S
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
      exact_mod_cast (b h (by omega) (Finset.mem_range.mp p))
    apply (Finset.sum_le_sum f).trans
    rw [Finset.sum_add_distrib]
    apply add_le_add _ (rents.sum_le_tsum _ (fun _ _ => by unfold rent;positivity))
    unfold g
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun h m => Finset.mem_range.mpr (Finset.mem_filter.mp m).2)
      (fun _ _ _ => by unfold mass;positivity)
  have a := fee H w Q d
  unfold S at t
  linarith

theorem window (bad : ∃ x, 0<x ∧ ¬Converges x) (N w Q d : ℕ) :
    ∃ h H, N≤h ∧ h<H ∧ M H≤2*(M h+reserve+1+d*bill w Q)+1 ∧
      2^(h+1)<(h+1)^2*(forest H w Q d h).card := by
  let C := 2*(M N+reserve+1+d*bill w Q)
  have e := GuardBloomRate.large bad C
  let H := Nat.find e
  have g : C<M H := Nat.find_spec e
  have l : M N+reserve+cost (level H) (level H+1)+d*bill w Q<M H := by
    unfold C at g;linarith [GuardBloomRate.upper H]
  obtain ⟨h,a,b,v⟩ := ForestClear.select l
  refine ⟨h,H,a,b,?_,v⟩
  have q : M (H-1)≤C := not_lt.mp (Nat.find_min e (show H-1<H by omega))
  have m := GuardBloomRate.step (H-1)
  rw [Nat.sub_add_cancel (by omega)] at m
  unfold C at q
  linarith [GuardBloomWindow.mono a]

set_option exponentiation.threshold 6400 in
theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) (w Q d : ℕ) :
    ∃ᶠ h : ℕ in atTop, ∃ H, h<H ∧ M H≤2*(M h+reserve+1+(d+1:ℕ)*IslandPortTrim.bill w Q)+1 ∧
      ∃ i g r x X T, Frame h i g r x X ∧ StripLate.Large h i g x X T ∧ StripTree.Clear h i g r T ∧
      (∀ t∈T, r+2^i*t∈rows (clip H) (level H) (level H+1) h) ∧
      (∀ t∈T, ∀ a<2^w, ∃ j A, Group H w Q d h (r+2^i*t) a j A ∧
        ∀ side, 2^(j-(h+w)) <
          (A.image (fun y => IslandPortFresh.trace h w j y side)).card*(j-(h+w)+1)^2) ∧
      (∀ t∈T, ∀ u∈T, ∀ m k, run (r+2^i*t) m ≠ run (r+2^i*u+1) k) := by
  classical
  apply frequently_atTop.2
  intro N
  obtain ⟨h,H,l,b,c,v⟩ := ForestClear.window bad (max N (2^6144)) w Q (d+1)
  obtain ⟨a,z⟩ := max_le_iff.mp l
  have hp : 6144≤h.log2 := (Nat.le_log2 (by
    have := (Nat.two_pow_pos 6144).trans_le z
    omega : h≠0)).mpr z
  let S := forest H w Q (d+1) h
  have sub : S⊆SafeSources.pool h := fun _ e =>
    (Finset.mem_filter.mp (IslandPortDeadline.inside e).2).1
  have hh : 1024 ≤ h := (show 1024 ≤ 2^10 by decide).trans
    ((Nat.pow_le_pow_right (by decide : 0<2) (by omega : 10≤h.log2)).trans
    (Nat.log2_self_le (by omega : h≠0)))
  obtain ⟨i,g,r,x,X,T,f,q,s,clear⟩ := StripTree.select hp hh sub v
  refine ⟨h,a,H,b,c,i,g,r,x,X,T,f,q,clear,fun t e => base H w Q (d+1) h (s t e),?_,?_⟩
  · intro t e a m
    obtain ⟨j,A,b⟩ := IslandPortDeadline.branch (s t e) m
    exact ⟨j,A,b,IslandPortFresh.volume b⟩
  have color (t) (e : t∈T) : Converges (r+2^i*t) ∧ ¬Converges (r+2^i*t+1) :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp (sub (s t e))).1).2.1.1.2
  intro t e j d m k
  apply StripIntercept.never
  exact fun eq => (color j d).2 (eq.mp (color t e).1)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestClear.select, #[`IslandPortDeadline.fee, `IslandPortDeadline.inside]),
      (`ForestClear.window, #[`ForestClear.select, `GuardBloomRate.large]),
      (`ForestClear.forced, #[`ForestClear.window, `StripTree.select, `IslandPortDeadline.branch,
        `IslandPortFresh.volume, `StripIntercept.never])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestClear
