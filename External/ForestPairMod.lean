import ForestPairResidue

namespace ForestPairMod
open Clock24 CrossScale

theorem residue {x y d k u p z w : ℕ} (P:x%2^d=y%2^d) (K:odds x d=k) (D:d≤u) (L:k≤p) :
    let R := Nat.dist (2^(u-d)*z+3^(p-k)*run y d) (2^(u-d)*w+3^(p-k)*run x d)
    Nat.ModEq (3^p) (2^(u-d)*z) (2^(u-d)*w+R) ∨
    Nat.ModEq (3^p) (2^(u-d)*w) (2^(u-d)*z+R) := by
  intro R
  have eq : 2^d*R=Nat.dist (2^u*z+3^p*y) (2^u*w+3^p*x) :=
    ForestPairResidue.scale P K D L
  unfold Nat.dist at eq
  have side (a b c e : ℕ) (h : 2^u*a+3^p*c=2^u*b+3^p*e+2^d*R) :
      Nat.ModEq (3^p) (2^(u-d)*a) (2^(u-d)*b+R) := by
    apply Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow p d (by decide : Nat.Coprime 3 2))
    rw [mul_add,←mul_assoc,←mul_assoc,←pow_add,Nat.add_sub_of_le D]
    have left : Nat.ModEq (3^p) (2^u*a+3^p*c) (2^u*a) := Nat.add_mul_mod_self_left _ _ _
    have right : Nat.ModEq (3^p) (2^u*b+3^p*e) (2^u*b) := Nat.add_mul_mod_self_left _ _ _
    rw [h] at left
    exact left.symm.trans (right.add_right _)
  rcases le_total (2^u*z+3^p*y) (2^u*w+3^p*x) with l|l
  · exact Or.inr (side w z x y (by omega))
  · exact Or.inl (side z w y x (by omega))

theorem uniq {s p w v j : ℕ} (h:Nat.ModEq (3^p) (2^s*w+j) (2^s*v+j)) : w%3^p=v%3^p :=
  Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow p s (by decide : Nat.Coprime 3 2))
    (Nat.ModEq.add_right_cancel' j h)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestPairMod.residue, #[`ForestPairResidue.scale,`Nat.ModEq.cancel_left_of_coprime]),
      (`ForestPairMod.uniq, #[`Nat.ModEq.add_right_cancel',`Nat.ModEq.cancel_left_of_coprime])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestPairMod
