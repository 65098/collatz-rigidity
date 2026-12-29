import ForestWaitMeet

namespace ForestWaitPair
open ForestGateFamily Clock24 CrossScale ForestWaitMeet

theorem pair {n r u k p i j q : ℕ} (h : 2^128≤n) (R : r≤u)
    (X : odds (i+2^r*q) r=k) (Y : odds (j+2^r*q) r=k)
    (P : odds (i+2^r*q) u=p) (F : odds (j+2^r*q) u=p)
    (E : run (i+2^r*q) u=run (j+2^r*q) u)
    (D : 2^(15*height n/100)≤Nat.dist (run i r) (run j r))
    (G : Good n (run i r+3^k*q)) (H : Good n (run j r+3^k*q)) :
    r+45*height n/100<u ∧ ∀ t≤r+45*height n/100,run (i+2^r*q) t≠run (j+2^r*q) t := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le R
  have a := (DeepFork.shadow i q r).2
  have b := (DeepFork.shadow j q r).2
  rw [←(DeepFork.shadow i q r).1,X] at a
  rw [←(DeepFork.shadow j q r).1,Y] at b
  rw [shifted,shifted,a,b] at E
  rw [ChargeLanding.splitOdds,X,a] at P
  rw [ChargeLanding.splitOdds,Y,b] at F
  have sep : 2^(15*height n/100)≤Nat.dist (run i r+3^k*q) (run j r+3^k*q) := by
    unfold Nat.dist at *
    omega
  obtain ⟨l,no⟩ := delay h G H sep E (Nat.add_left_cancel (P.trans F.symm))
  refine ⟨by omega,?_⟩
  intro t T e
  rcases le_total r t with L|L
  · obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le L
    rw [shifted,shifted,a,b] at e
    exact no s (by omega) e
  have w : run (i+2^r*q) r=run (j+2^r*q) r := by
    calc
      _ = run (run (i+2^r*q) t) (r-t) := by rw [←shifted,Nat.add_sub_of_le L]
      _ = _ := by rw [e,←shifted,Nat.add_sub_of_le L]
  rw [a,b] at w
  exact no 0 (Nat.zero_le _) w

open Lean in
run_cmd do
  let n := `ForestWaitPair.pair
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Quot.sound,`Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`DeepFork.shadow,``shifted,`ChargeLanding.splitOdds,`ForestWaitMeet.delay] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestWaitPair
