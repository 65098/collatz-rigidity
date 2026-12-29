import ForestLateTriple

namespace ForestTriDisjoint
open ForestLateTriple ForestLateTable GuardDualTable StripTriGraph StripTriStamp
open StripGateBridge StripBucketJoint Finset Classical
variable {n : ℕ}

theorem read {h m k : ℕ} {c : Code} {e : ℕ × ℕ}
    (a : 5000≤n) (b : k<m) (l : m<h) (v : Actual n h m k c e) :
    c.2 = (V k (precision n) c.1.2.2 e.2 / 2^(m-k)) % 2^(h-m) +
      2^(h-m) * (U h (precision n) c.1.1 e.1 % 2^(precision n-(h-m))) := by
  obtain ⟨F,j,r,t,s,rfl,rfl,rfl,rfl,rfl⟩ := v
  have d := ok s
  have w := (tune a (d.2 j).1).2.1
  have p := (d.2 j).1.2
  have q := (d.2 t).1.1
  have z := Nat.pow_dvd_pow 2 (show F.h j-F.h r≤precision n-(F.h r-F.h t) by omega)
  dsimp only [code]
  rw [(recover a d t).2,(recover a d j).1,← overlap a d b, overlap a d l,
    Nat.mod_mod_of_dvd _ z,Nat.mod_add_div]

theorem disjoint {S : Finset ℕ} {D : ℕ → Data n} (a : 2^128≤n) (g : Kept S D)
    {i l} (u : i∈S) (v : l∈S) (ne : i≠l) {j r k : Fin (n+1)}
    (b : (D i).h k<(D i).h r) (c : (D i).h r<(D i).h j) :
    Disjoint (slice (D i) j r k) (slice (D l) j r k) := by
  apply disjoint_left.mpr
  intro e x y
  have act (F : Data n) (p : e∈slice F j r k) :
      Actual n (F.h j) (F.h r) (F.h k) (code F j r k) e :=
    (mem_filter.mp ((StripTriCost.spec _ _ _ _ _).1 p)).2
  have t := g.1.1.1.1.2.1 i u l v
  have z := act (D l) y
  rw [← (t j).1,← (t r).1,← (t k).1] at z
  have w : 5000≤n := by omega
  apply ne
  apply inject w g r u v
  have f := read w b c (act (D i) x)
  have h := read w b c z
  dsimp only [code] at f h
  rw [g.2.2.1 i u l v k,g.2.2.1 i u l v j] at f
  exact f.trans h.symm

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTriDisjoint.read, #[`StripTriStamp.recover,`StripTriGraph.overlap,
        `StripGateBridge.tune,`Nat.mod_add_div]),
      (`ForestTriDisjoint.disjoint, #[`StripTriCost.spec,`ForestTriDisjoint.read,
        `ForestLateTable.inject])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestTriDisjoint
