import ForestOddSchedule
import ForestOddChain

namespace ForestOddEvents
open Clock24 CrossScale ForestOddSchedule

theorem events {n m b x z : ℕ} (h : ForestOddChain.Chain n m b x z) :
    ∃ t,run x t=z ∧ m≤odds x t ∧ ∃ J : ℕ → ℕ,
      (∀ i<m, Event n b x t i (J i)) ∧ ∀ i<m,∀ k < i,J i<J k := by
  induction h with
  | zero b x => exact ⟨0,rfl,Nat.zero_le _,fun _ => 0,by simp⟩
  | @push m b x y z tail step ih =>
    obtain ⟨v,t,X,_,L,R,Q,s,j,G,H,l,P,o,f,lo,hi,_⟩ := step
    obtain ⟨w,e,a,J,E,M⟩ := ih
    let K := fun i => if i=m then j else t+J i
    refine ⟨t+w,by rw [shifted,L.1,e],?_,K,?_,?_⟩
    · have one : 1≤odds x t := by
        obtain ⟨d,D⟩ := Nat.exists_eq_add_of_le (show j+1≤t from l)
        rw [D,ChargeLanding.splitOdds,odds,o]
        omega
      rw [ChargeLanding.splitOdds,L.1]
      omega
    · intro i I
      by_cases r : i=m
      · subst i
        rw [show K m=j by simp [K]]
        refine ⟨0,v,t,s,Nat.zero_le _,by omega,by omega,X,?_,?_,Q,G,by omega,?_,f,o,lo,hi⟩
        · rw [Nat.zero_add,L.1];exact L
        · rw [Nat.zero_add,L.1];exact R
        · simpa only [odds,zero_add] using P
      rw [show K i=t+J i by simp [K,r]]
      apply ForestOddSchedule.shift
      rw [L.1]
      exact E i (by omega)
    intro i I k h
    have km : k≠m := by omega
    simp only [K,if_neg km]
    split
    · omega
    exact Nat.add_lt_add_left (M i (by omega) k h) _

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestOddEvents.events, #[`ForestOddChain.Chain.rec,`ForestOddSchedule.shift,
        `ChargeLanding.splitOdds,`Clock24.shifted])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestOddEvents
