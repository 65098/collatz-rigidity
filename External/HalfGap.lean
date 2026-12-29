import LocalDiversity

namespace HalfGap
open IslandRestart SafeSources LocalDiversity Classical

theorem late {h x t : ℕ} (l : 2^128≤h) (g : ¬IslandLadderLog.badAt h x)
    (p : First (h/8) x t) : h/2 ≤ t := by
  let k := IslandLadderLog.step h
  let n := (h/8)/k
  have m : 32768≤k := by unfold k IslandLadderLog.step; omega
  have e : n*k≤h/8 := Nat.div_mul_le_self _ _
  have r : h/8<n*k+k := by
    have a := Nat.mod_add_div (h/8) k
    have b := Nat.mod_lt (h/8) (by omega : 0<k)
    rw [mul_comm k] at a
    unfold n
    omega
  have s : 100*k≤h := by
    have := StripSpan.small l
    unfold k
    omega
  have z : 32768*n≤n*k := by rw [mul_comm]; exact Nat.mul_le_mul_left _ m
  change ¬IslandLadder.Fail k h x at g
  obtain ⟨u,a,_,b⟩ := IslandLadder.ladder g n (by omega)
  have v := StripClock.first_le a p e
  omega

theorem localBound {h x m : ℕ} (l : 2^128≤h) (b : m ≤ h/2) {Y : Finset ℝ}
    (v : Covers h x m Y) :
    (node h x m).card * 2^(m+StripSigned.K (h/8)+1) ≤ Y.card * 2^(h+1) := by
  have w (x : ℕ) : ∃ i j : ℕ, x∈pool h →
      First (h/8) x i ∧ First (h/8) (x+1) j ∧ max i j ≤ h+1 ∧
        StripSigned.K (h/8)+1 ≤ max i j-min i j := by
    by_cases t : x∈pool h
    · obtain ⟨m,p⟩ := Finset.mem_filter.mp t
      have e : ¬StripLockGap.exception (ActiveWalk.window 5 1) h x :=
        fun a => a.elim p.1 p.2
      obtain ⟨i,j,a,b,c,_,f⟩ := StripLockGap.bound l (Finset.mem_filter.mp m).2 e
      exact ⟨i,j,fun _ => ⟨a,b,by omega,f⟩⟩
    exact ⟨0,0,fun a => (t a).elim⟩
  choose I J f using w
  have s : pool h ⊆ Finset.range (2^(h+1)) := by
    rw [pow_succ']
    intro x t
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp t).1).1
  have sub : node h x m ⊆ pool h := Finset.filter_subset _ _
  rw [add_assoc m]
  apply PrefixGap.localBound (sub.trans s) (fun y u => f y (sub u)) _ (x%2^m)
    (fun _ u => (Finset.mem_filter.mp u).2) Y
  · intro y u
    exact v y u _ _ (f y (sub u)).1 (f y (sub u)).2.1
  intro y u
  obtain ⟨o,p,_⟩ := f y (sub u)
  have g := (Finset.mem_filter.mp (Finset.mem_filter.mp (sub u)).1).2
  exact le_min (b.trans (late l (fun t => g.1.2 (.inl t)) o))
    (b.trans (late l (fun t => g.1.2 (.inr t)) p))

open Lean in
run_cmd do
  for (n,deps) in #[
      (`HalfGap.late, #[`IslandLadder.ladder, `StripSpan.small, `StripClock.first_le]),
      (`HalfGap.localBound, #[`PrefixGap.localBound, `StripLockGap.bound, `HalfGap.late])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end HalfGap
