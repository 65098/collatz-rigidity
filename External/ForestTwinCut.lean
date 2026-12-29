import ForestPathResult

namespace ForestTwinCut
open Clock24 CrossScale

theorem cut {i j r q k p m t u : ℕ} (R:r≤t) (T:t<u)
    (X:odds (i+2^r*q) r=k) (Y:odds (j+2^r*q) r=k)
    (P:odds (i+2^r*q) u=p) (Q:odds (j+2^r*q) u=p)
    (E:run (i+2^r*q) t=run (j+2^r*q) t)
    (F:∀ d<t,run (i+2^r*q) d≠run (j+2^r*q) d)
    (M:odds (run (i+2^r*q) t) (u-t)=m) :
    let x:=run i r+3^k*q
    let y:=run j r+3^k*q
    odds x (t-r)=p-m-k ∧ odds y (t-r)=p-m-k ∧ run x (t-r)=run y (t-r) ∧
    (∀ d<t-r,run x d≠run y d) ∧ run x (t-r)=run (i+2^r*q) t := by
  have step (a : ℕ) (K:odds (a+2^r*q) r=k) (L:odds (a+2^r*q) u=p)
      (N:odds (run (a+2^r*q) t) (u-t)=m) :
      run (a+2^r*q) r=run a r+3^k*q ∧ odds (run a r+3^k*q) (t-r)=p-m-k := by
    obtain ⟨o,g⟩ := DeepFork.shadow a q r
    rw [←o,K] at g
    have b := ChargeLanding.splitOdds (a+2^r*q) r (t-r)
    have c := ChargeLanding.splitOdds (a+2^r*q) t (u-t)
    rw [Nat.add_sub_of_le R,K,g] at b
    rw [Nat.add_sub_of_le T.le,L,N] at c
    exact ⟨g,by omega⟩
  obtain ⟨a,b⟩ := step i X P M
  obtain ⟨c,d⟩ := step j Y Q (by rw [←E];exact M)
  refine ⟨b,d,?_,?_,?_⟩
  · rw [←a,←c,←shifted,←shifted,Nat.add_sub_of_le R,E]
  · intro s S
    rw [←a,←c,←shifted,←shifted]
    exact F _ (by omega)
  · rw [←a,←shifted,Nat.add_sub_of_le R]

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTwinCut.cut, #[`DeepFork.shadow,`ChargeLanding.splitOdds,``shifted])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTwinCut
