import ForestDelayedResult

namespace ForestOddRank
open Clock24 CrossScale Finset

noncomputable def stamp (x t i : ℕ) : ℕ :=
  ∑ j ∈ range t, if odds x j=i ∧ run x j%2=1 then 2^j else 0

theorem zero {x t i : ℕ} (h : odds x t ≤ i) : stamp x t i=0 := by
  induction t with
  | zero => simp [stamp]
  | succ t ih =>
    rw [odds] at h
    unfold stamp at *
    rw [sum_range_succ,ih (by omega),if_neg (by omega),add_zero]

theorem old {x t i : ℕ} (h : i<odds x t) : stamp x (t+1) i=stamp x t i := by
  unfold stamp
  rw [sum_range_succ,if_neg (by omega),add_zero]

theorem fresh {x t : ℕ} (h : run x t%2=1) : stamp x (t+1) (odds x t)=2^t := by
  have z := zero (x:=x) (t:=t) le_rfl
  unfold stamp at *
  rw [sum_range_succ,z,if_pos ⟨rfl,h⟩,zero_add]

theorem value {x t i : ℕ} (h : i<odds x t) :
    ∃ j<t, odds x j=i ∧ run x j%2=1 ∧ stamp x t i=2^j := by
  induction t with
  | zero => simp [odds] at h
  | succ t ih =>
    by_cases p : i<odds x t
    · obtain ⟨j,l,g,r,q⟩ := ih p
      exact ⟨j,by omega,g,r,(old p).trans q⟩
    rw [odds] at h
    have e : i=odds x t := by omega
    subst i
    exact ⟨t,by omega,rfl,by omega,fresh (by omega)⟩

theorem expand (x t : ℕ) : 2^t*run x t = 3^odds x t*x +
    ∑ i ∈ range (odds x t), 3^(odds x t-1-i)*stamp x t i := by
  change OddCharge.top x t = OddCharge.base x t + _
  induction t with
  | zero => simp [OddCharge.top,OddCharge.base,run,odds]
  | succ t ih =>
    rcases OddCharge.update x t with ⟨h,u,v⟩|⟨h,u,v⟩
    · rw [u,v,ih,odds,h,add_zero]
      apply congrArg (OddCharge.base x t + ·)
      exact sum_congr rfl fun i I => by rw [old (mem_range.mp I)]
    rw [u,v,ih,odds,h,sum_range_succ,fresh h]
    have eq : (∑ i ∈ range (odds x t), 3^(odds x t+1-1-i)*stamp x (t+1) i) =
        3*(∑ i ∈ range (odds x t), 3^(odds x t-1-i)*stamp x t i) := by
      rw [mul_sum]
      refine sum_congr rfl fun i I => ?_
      have l := mem_range.mp I
      rw [old l,show odds x t+1-1-i=odds x t-1-i+1 by omega,pow_succ']
      ring
    rw [eq,show odds x t+1-1-odds x t=0 by omega,pow_zero,one_mul]
    ring

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestOddRank.zero, #[`Finset.sum_range_succ]),
      (`ForestOddRank.old, #[`Finset.sum_range_succ]),
      (`ForestOddRank.fresh, #[`ForestOddRank.zero]),
      (`ForestOddRank.value, #[`ForestOddRank.old,`ForestOddRank.fresh]),
      (`ForestOddRank.expand, #[`ForestOddRank.old,`ForestOddRank.fresh,`OddCharge.update])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestOddRank
