import StripRectRows

namespace ForestTriBlock
open GuardDualTable ForestLateTable StripBucketJoint StripTriGraph StripTriStamp StripGateBridge Finset

theorem fixed {n : ℕ} {S : Finset ℕ} {D : ℕ → Data n} (a : 5000≤n) (g : Kept S D)
    {i k} (u : i∈S) (v : k∈S) {j r : Fin (n+1)} (o : (D i).h r<(D i).h j) :
    let B := 2^(precision n-((D i).h j-(D i).h r))
    hi (D i) j / B = hi (D k) j / B := by
  have s := g.1.1.1.1.2.1 i u k v
  have e := ForestTriRight.high a (ok (source g u)) o
  rw [(s j).1,(s r).1,(g.1.1.1.2 i u k v).1] at e
  rw [(s j).1,(s r).1] at o ⊢
  exact e.trans (ForestTriRight.high a (ok (source g v)) o).symm

theorem apart {n : ℕ} {S W : Finset ℕ} {D F : ℕ → Data n}
    (a : 5000≤n) (g : Kept S D) (f : Kept W F) {i l} (u : i∈S) (v : l∈W)
    {j r J R : Fin (n+1)} (o : (D i).h r<(D i).h j) (p : (D i).h j=(F l).h J)
    (q : (D i).h r=(F l).h R) (t : tag (D i) j=tag (F l) J)
    (m : hi (D i) r=hi (F l) R) (ne : (D i).z j≠(F l).z J) :
    Disjoint (S.image fun b => (D b).z j) (W.image fun b => (F b).z J) := by
  apply disjoint_left.mpr
  intro z x y
  obtain ⟨k,w,rfl⟩ := mem_image.mp x
  obtain ⟨b,h,e⟩ := mem_image.mp y
  have eq : hi (D k) j = hi (F b) J := by
    have l1 := (recover a (ok (source g w)) j).1
    have l2 := (recover a (ok (source f h)) J).1
    rw [← (g.1.1.1.1.2.1 i u k w j).1,← g.2.2.1 i u k w j,p,t,
      (f.1.1.1.1.2.1 l v b h J).1,f.2.2.1 l v b h J,← e] at l1
    exact l1.symm.trans l2
  have lo := overlap a (ok (source g u)) o
  have high := fixed a g u w o
  dsimp only at high
  rw [p,q,m] at lo
  rw [p,q,eq] at high
  rw [p,q] at o
  have lowEq := lo.trans (overlap a (ok (source f v)) o).symm
  have highEq := high.trans (fixed a f v h o).symm
  apply ne
  apply (determine a (ok (source g u)) (ok (source f v)) p t ?_).1
  let B := 2^(precision n-((F l).h J-(F l).h R))
  exact (Nat.mod_add_div _ B).symm.trans ((congrArg₂ Nat.add lowEq
    (congrArg (B * ·) highEq)).trans (Nat.mod_add_div _ B))

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTriBlock.fixed, #[`ForestTriRight.high, `ForestLateTable.source]),
      (`ForestTriBlock.apart, #[`ForestTriBlock.fixed, `StripTriStamp.recover,
        `StripTriGraph.overlap, `StripTriStamp.determine, `Nat.mod_add_div])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTriBlock
