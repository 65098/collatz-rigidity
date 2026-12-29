import ForestTriBefore

namespace ForestTriLock
open FloorVisits Clock24

theorem lock {a x y b c d m j : ℕ} (L : Landing (2^a) x b d) (R : Landing (2^a) y c d)
    (P : odds x d=m) (Q : odds y d=m) (E : b%3^j=c%3^j)
    (D : x%3^(j-m)=y%3^(j-m)) (G : 2^d*m<3^j) : x%2^d=y%2^d := by
  obtain ⟨l,h⟩ := GuardPackSpace.line L P
  obtain ⟨r,k⟩ := GuardPackSpace.line R Q
  have p := (show Nat.ModEq (3^(j-m)) x y from D).mul_left' (3^m)
  rw [←pow_add] at p
  have q : Nat.ModEq (3^j) (3^m*x) (3^m*y) :=
    p.of_dvd (pow_dvd_pow 3 (by omega))
  have g := (show Nat.ModEq (3^j) b c from E).mul_left (2^d)
  have e : Nat.ModEq (3^j) (2^d*b-3^m*x) (2^d*c-3^m*y) := by
    apply Nat.ModEq.add_left_cancel q
    rwa [Nat.add_sub_of_le l,Nat.add_sub_of_le r]
  unfold Nat.ModEq at e
  rw [Nat.mod_eq_of_lt (by omega : 2^d*b-3^m*x<3^j),
    Nat.mod_eq_of_lt (by omega : 2^d*c-3^m*y<3^j)] at e
  have eq : 2^d*c+3^m*x=2^d*b+3^m*y := by omega
  have v := congrArg (fun z => z%2^d) eq
  simp only [Nat.mul_add_mod_self_left] at v
  exact Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow d m (by decide : Nat.Coprime 2 3)) v

open Lean in
run_cmd do
  let n := `ForestTriLock.lock
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Quot.sound,`Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`GuardPackSpace.line,`Nat.ModEq.of_dvd,`Nat.ModEq.cancel_left_of_coprime] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestTriLock
