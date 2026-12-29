import ForestTriBefore

namespace ForestTriPrefixLock
open Clock24 CrossScale

theorem «prefix» {x y i s d j m:ℕ} (I:i<s) (O:odds (run x i) (s+d-i)=j)
    (P:odds (run x s) d=m) (E:run x i%2^(s-i)=run y i%2^(s-i)) :
    run x s%3^(j-m)=run y s%3^(j-m) ∧
    (run x s%2^d=run y s%2^d → run x i%2^(s+d-i)=run y i%2^(s+d-i)) := by
  let a := run x i
  let b := run y i
  let t := s-i
  have e : s+d-i=t+d := by unfold t;omega
  have l : i+t=s := Nat.add_sub_of_le I.le
  rw [e,ChargeLanding.splitOdds,←shifted,l,P] at O
  have g : odds a t=j-m := by unfold a;omega
  have A := DeepFork.shadow (a%2^t) (a/2^t) t
  have B := DeepFork.shadow (a%2^t) (b/2^t) t
  rw [Nat.mod_add_div,g] at A
  have eb : a%2^t+2^t*(b/2^t)=b := by
    rw [show a%2^t=b%2^t from E,Nat.mod_add_div]
  rw [eb,←A.1] at B
  have X : run x s=run (a%2^t) t+3^(j-m)*(a/2^t) := by
    rw [A.1,←A.2]
    simpa only [l] using shifted x i t
  have Y : run y s=run (a%2^t) t+3^(j-m)*(b/2^t) := by
    rw [←B.2]
    simpa only [l] using shifted y i t
  rw [X,Y]
  constructor
  · rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left]
  intro H
  have q : Nat.ModEq (2^d) (a/2^t) (b/2^t) :=
    Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow d (j-m) (by decide : Nat.Coprime 2 3))
      (Nat.ModEq.add_left_cancel' _ H)
  have r := (q.mul_left' (2^t)).add_left (a%2^t)
  rw [Nat.mod_add_div,eb] at r
  rw [e,pow_add]
  exact r

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTriPrefixLock.prefix, #[`DeepFork.shadow,`ChargeLanding.splitOdds,`Nat.ModEq.cancel_left_of_coprime])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTriPrefixLock
