import ForestTriBlock
import GuardLinkRect

namespace ForestRectLeft
open GuardDualTable ForestLateTable StripBucketJoint StripTriGraph StripTriStamp StripGateBridge
open StripRectThrough Finset

theorem residue {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ}
    (a : 5000≤n) (d : Ok F) (o : F.h r<F.h j) (w : Box F j r k L R) {z} (x : z∈L) :
    hi F j % 2^(precision n-(F.h j-F.h r)) =
      U (F.h j) (precision n) (tag F j) z % 2^(precision n-(F.h j-F.h r)) := by
  obtain ⟨W,E,g,i,u,J,M,K,h,b,_,c,e⟩ := StripRectThrough.lift w x w.2.1
  have q := ok (source g.1.1.1 u)
  have v := overlap a q (show (E i).h M<(E i).h J by omega)
  have t : tag (E i) J = tag F j := congrArg (fun s : Code => s.1.1) c
  have m : hi (E i) M = hi F r := congrArg Prod.snd c
  rw [← (recover a q J).1,h,b,t,(Prod.mk.inj e).1,m] at v
  exact (overlap a d o).trans v.symm

theorem disjoint {n : ℕ} {S : Finset ℕ} {D : ℕ → Data n} (a : 5000≤n)
    (g : ready S D) {i l} (u : i∈S) (v : l∈S) (ne : i≠l) {j r k : Fin (n+1)}
    {L R P Q : Finset ℕ} (o : (D i).h r<(D i).h j)
    (w : Box (D i) j r k L R) (b : Box (D l) j r k P Q) : Disjoint L P := by
  apply disjoint_left.mpr
  intro z x y
  have d := g.1.1.1
  have s := d.1.1.1.1.2.1 i u l v
  have m := residue a (ok (source d u)) o w x
  have h := ForestTriBlock.fixed a d u v o
  dsimp only at h
  rw [(s j).1,(s r).1,d.2.2.1 i u l v j] at m
  rw [(s j).1,(s r).1] at o h
  have e := m.trans (residue a (ok (source d v)) o b y).symm
  apply ne
  apply ForestLateTable.inject a d j u v
  let B := 2^(precision n-((D l).h j-(D l).h r))
  exact (Nat.mod_add_div _ B).symm.trans ((congrArg₂ Nat.add e
    (congrArg (B * ·) h)).trans (Nat.mod_add_div _ B))

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestRectLeft.residue, #[`StripRectThrough.lift, `StripTriStamp.recover, `StripTriGraph.overlap]),
      (`ForestRectLeft.disjoint, #[`ForestRectLeft.residue, `ForestTriBlock.fixed,
        `ForestLateTable.inject, `Nat.mod_add_div])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestRectLeft
