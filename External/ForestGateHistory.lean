import StripReturnLane
import StripGateClock

namespace ForestGateHistory
open GuardSourceTower GuardBloomCost IslandPortEarliestFee StripReturn Filter Classical

theorem inside {S : Pool} (p : ∀ j, S j⊆IslandPortLowShare.edge j) (f : ℕ → ℕ) (n : ℕ) :
    StripBillRange.inside (band S f n) 1 (f n) := by
  have k {j y} (v : y∈band S f n j) : y∈IslandPortLowShare.edge j ∧ edge f n≤j := by
    unfold band at v
    split at v
    next h => exact ⟨p j v,h.1⟩
    simp at v
  constructor
  · intro j y v
    rw [pow_succ']
    exact (Finset.mem_filter.mp (k v).1).1
  intro j y v
  have z := (Finset.mem_filter.mp (k v).1).2
  exact ⟨(k v).2,z.1,StripReturn.split ((Nat.two_pow_pos _).trans_le z.1) z.2⟩

theorem paid {S : Pool} (p : ∀ j, S j⊆IslandPortLowShare.edge j) {f q : ℕ → ℕ}
    (a : StrictMono f) (b : ∀ n, 1≤f n) (s : Summable (cost f q)) :
    Summable (mass (few S f q)) := by
  obtain ⟨C,c,d⟩ := ActiveWalk.allBad
  let P := few S f q
  have step (n) : total P (edge f (n+1)) ≤ total P (edge f n)+C*cost f q n := by
    let A := band S f n
    have l : (f n)^2≤edge f (n+1) := (Nat.pow_le_pow_left (a.monotone (Nat.le_succ n))
      2).trans (Nat.le_succ _)
    have y := StripBillRange.rare (ForestGateHistory.inside p f n) (q n) _ l
    have g : total (low A (q n)) (edge f (n+1)) ≤ C*cost f q n := by
      apply y.trans
      unfold StripReturn.cost
      rw [← mul_div_assoc C,le_div_iff₀ (by exact_mod_cast (b n) : 0<(f n:ℝ))]
      linarith only [mul_le_mul_of_nonneg_left (d _ (b n)) (by positivity : 0≤(q n:ℝ)+1)]
    apply le_trans _ (add_le_add le_rfl g)
    unfold total
    rw [← Finset.sum_range_add_sum_Ico _ (show edge f n≤edge f (n+1) by
      unfold edge;exact Nat.succ_le_succ (Nat.pow_le_pow_left (a.monotone (Nat.le_succ n)) 2))]
    apply add_le_add le_rfl
    apply Finset.sum_le_sum_of_subset_of_nonneg
      (show Finset.Ico (edge f n) (edge f (n+1))⊆Finset.range (edge f (n+1)) from
        fun _ v => Finset.mem_range.mpr (Finset.mem_Ico.mp v).2)
      (fun _ _ _ => by unfold mass;positivity) |>.trans' ?_
    apply Finset.sum_le_sum
    intro j v
    obtain ⟨r,t⟩ := Finset.mem_Ico.mp v
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro y u
    obtain ⟨m,w⟩ := Finset.mem_filter.mp u
    refine Finset.mem_filter.mpr ⟨by simpa [A,band,r,t] using m,le_of_not_gt fun z => ?_⟩
    exact w ⟨n,r,t,z⟩
  have z (n) : total P (edge f n) ≤ total P (edge f 0)+C*∑ i∈Finset.range n, cost f q i := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ];linarith [step n]
  apply summable_of_sum_range_le (c:=total P (edge f 0)+C*∑' i, cost f q i)
    (fun i => by unfold mass;positivity)
  intro n
  have v : n≤edge f n := (a.id_le n).trans (by unfold edge;have k := Nat.pow_le_pow_right (show 0<f n from b n) (by decide : 1≤2);rw [pow_one] at k;exact k.trans (Nat.le_succ _))
  apply le_trans _ ((z n).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (s.sum_le_tsum _ (fun i _ => by unfold StripReturn.cost;positivity)) c)))
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono v) (fun _ _ _ => by unfold mass;positivity)

theorem often {S : Pool} (p : ∀ j, S j⊆IslandPortLowShare.edge j)
    (h : ¬ Summable (StripGateClock.scaled S)) :
    ∃ᶠ n : ℕ in atTop, ∃ (y : ℕ) (T : Finset ℕ), n<T.card ∧ ∀ k∈T,
      (n+1)^6+1≤k ∧ k≤(n+2)^6 ∧ y%2^(k+1)∈S k := by
  let f := fun n : ℕ => (n+1)^3
  obtain ⟨a,b,c⟩ := StripReturnLane.cubic
  have v := ForestGateHistory.paid p a b c
  by_contra fail
  obtain ⟨N,r⟩ := eventually_atTop.mp (not_frequently.mp fail)
  have ne (n) : edge f n = (n+1)^6+1 := by unfold edge f; rw [← pow_mul]
  have m : Summable (mass S) := by
    apply v.congr_atTop
    filter_upwards [eventually_ge_atTop (edge f N)] with j l
    have eq : few S f id j = S j := by
      apply Finset.filter_true_of_mem
      intro y _
      rintro ⟨n,_,u,z⟩
      have t : N≤n := by
        by_contra! d
        exact (l.trans_lt u).not_ge
          (Nat.succ_le_succ (Nat.pow_le_pow_left (a.monotone d) 2))
      apply r n t
      refine ⟨y,visits (band S f n) j y,z,?_⟩
      intro k w
      have e := (Finset.mem_filter.mp w).2
      unfold band at e
      split at e
      next g =>
        rw [ne,ne] at g
        exact ⟨g.1,Nat.le_of_lt_succ g.2,e⟩
      simp at e
    unfold mass
    rw [eq]
  apply h
  apply Summable.of_nonneg_of_le (fun _ => by unfold StripGateClock.scaled; positivity) _ (m.mul_left 8)
  intro j
  apply (StripGateClock.cost S j).trans
  unfold mass
  rw [pow_succ]
  apply le_of_eq
  ring

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestGateHistory.inside, #[`StripReturn.split]),
      (`ForestGateHistory.paid, #[`ForestGateHistory.inside, `StripBillRange.rare]),
      (`ForestGateHistory.often, #[`ForestGateHistory.paid, `StripReturnLane.cubic, `StripGateClock.cost])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestGateHistory
