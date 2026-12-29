import ForestReturnResult
import Mathlib.Data.Nat.Dist

namespace ForestPairResidue
open Clock24 CrossScale

theorem scale {x y d k u p z w : ℕ} (P:x%2^d=y%2^d) (K:odds x d=k) (D:d≤u) (L:k≤p) :
    2^d*Nat.dist (2^(u-d)*z+3^(p-k)*run y d) (2^(u-d)*w+3^(p-k)*run x d)=
      Nat.dist (2^u*z+3^p*y) (2^u*w+3^p*x) := by
  have step (a : ℕ) (A : x%2^d=a%2^d) :
      2^d*(3^(p-k)*run a d)+3^p*(x%2^d)=2^d*(3^(p-k)*run (x%2^d) d)+3^p*a := by
    have l := DeepFork.shadow (x%2^d) (x/2^d) d
    rw [Nat.mod_add_div,K] at l
    have r := DeepFork.shadow (x%2^d) (a/2^d) d
    have g := Nat.mod_add_div a (2^d)
    rw [←A] at g
    rw [g,←l.1] at r
    rw [r.2,mul_add,mul_add]
    have eq : 2^d*(3^(p-k)*(3^k*(a/2^d)))=3^p*(2^d*(a/2^d)) := by
      rw [←mul_assoc (3^(p-k)),←pow_add,Nat.sub_add_cancel L];ring
    rw [eq]
    linarith only [congrArg (fun v => 3^p*v) g]
  have a := step x rfl
  have b := step y P
  unfold Nat.dist
  rw [mul_add, Nat.mul_sub, Nat.mul_sub]
  simp only [mul_add (2^d),←mul_assoc (2^d) (2^(u-d)),←pow_add,Nat.add_sub_of_le D]
  omega

theorem odd {x y s m z w : ℕ} (S:0<s) (N:x%2≠y%2) :
    Nat.dist (2^s*z+3^m*y) (2^s*w+3^m*x)%2=1 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero S.ne'
  obtain ⟨a,e⟩ := (show Odd (3:ℕ) from ⟨1,rfl⟩).pow (n:=m)
  unfold Nat.dist
  rw [pow_succ',e,add_mul,add_mul,one_mul,one_mul,mul_assoc 2,mul_assoc 2,mul_assoc 2,mul_assoc 2]
  omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestPairResidue.scale, #[`DeepFork.shadow,`Nat.mul_sub]),
      (`ForestPairResidue.odd, #[`Odd.pow])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestPairResidue
