import ForestTriTreeWeight

namespace ForestTriLift
open ForestTriTreeWeight Finset

theorem target {W : Finset ℕ} {f : ℕ→ℕ} {q j z v : ℕ}
    (H : full (W.image f) j (f q)) (E : v%3^j=(f q+z)%3^j) :
    ∃ w∈W,(f w+z)%3^(j+1)=v%3^(j+1) := by
  let m := 3^(j+1)
  let a := (v+m-z%m)%m
  have p : 0<m := by unfold m; positivity
  have L : a<m := Nat.mod_lt _ p
  have A : Nat.ModEq m (a+z) v := by
    have r := Nat.mod_lt z p
    have e : Nat.ModEq m a (v+m-z%m) := Nat.mod_mod ..
    apply (e.add (show Nat.ModEq m z (z%m) from (Nat.mod_mod ..).symm)).trans
    rw [Nat.sub_add_cancel (by omega : z%m≤v+m)]
    exact Nat.add_mod_right _ _
  have B : Nat.ModEq (3^j) (a+z) (f q+z) :=
    (A.of_dvd (pow_dvd_pow 3 (Nat.le_succ j))).trans E
  have C : a%3^j=f q%3^j := Nat.ModEq.add_right_cancel' z B
  have D : a/3^j<3 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by
    rw [mul_comm,←pow_succ]; exact L)
  obtain ⟨y,Y,g⟩ := H _ D
  obtain ⟨w,I,rfl⟩ := mem_image.mp Y
  rw [←C,Nat.mod_add_div] at g
  exact ⟨w,I,((show Nat.ModEq m (f w) a from g.trans (Nat.mod_eq_of_lt L).symm).add_right z).trans A⟩

open Lean in
run_cmd do
  let n := `ForestTriLift.target
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Quot.sound,`Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestTriTreeWeight.full,`Nat.mod_add_div,`Nat.ModEq.add_right_cancel'] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestTriLift
