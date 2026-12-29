import ForestTriGrowth
import ForestTriEdges
import ForestTriDisjoint
import ForestTriSpan

namespace ForestTriVolume
open ForestGateFamily ForestLateTable ForestLateTriple GuardDualTable StripTriCost
open Filter GateTest Finset Classical
variable {n : ℕ} {S : Finset ℕ} {D : ℕ → Data n}

def Rich (F : Data n) (j r k : Fin (n+1)) :=
  F.h k < F.h r ∧ F.h r < F.h j ∧
  2^(n/4) ≤ lim n (F.h j) (F.h j-F.h r) ∧
  2^(n/4) ≤ lim n (F.h j) (F.h r-F.h k)

theorem many {F : Data n} {j r k : Fin (n+1)} (f : Linked F) (y : Rich F j r k) :
    (2^(n/4)+1)^2 ≤ (slice F j r k).card := by
  obtain ⟨b,l,x,z⟩ := y
  rw [pow_two]
  apply (Nat.mul_le_mul (Nat.succ_le_succ x) (Nat.succ_le_succ z)).trans
  exact ForestTriEdges.lower ⟨_,f j r k b l⟩ (StripTriCost.spec ..).2.1

theorem volume (a : 2^128≤n) (g : Kept S D) {j r k : Fin (n+1)}
    (f : ∀ i∈S, Linked (D i) ∧ Rich (D i) j r k) :
    S.card*(2^(n/4)+1)^2 ≤ (S.biUnion fun i => slice (D i) j r k).card := by
  have sep : Set.PairwiseDisjoint (S:Set ℕ) (fun i => slice (D i) j r k) := by
    intro i u l v ne
    exact ForestTriDisjoint.disjoint a g u v ne (f i u).2.1 (f i u).2.2.1
  rw [card_biUnion sep,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun i u => many (f i u).1 (f i u).2

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∃ (S : Finset ℕ) (D : ℕ → Data n) (j r k : Fin (n+1)),
      Kept S D ∧ 2^(97*height n/100) ≤ S.card ∧
      (∀ i∈S, GuardDualLift.Long (D i) ∧ Linked (D i) ∧ Rich (D i) j r k) ∧
      S.card*(2^(n/4)+1)^2 ≤ (S.biUnion fun i => slice (D i) j r k).card := by
  apply ((ForestLateTriple.forced bad).and_eventually
    (ForestTriGrowth.lower.and (eventually_ge_atTop (2^128)))).mono
  rintro n ⟨⟨S,D,g,f,w⟩,b,a⟩
  obtain ⟨i,u⟩ := card_pos.mp ((Nat.two_pow_pos _).trans_le w)
  have m := g.1.1.1.1
  obtain ⟨j,r,k,x,y,p,q⟩ := ForestTriSpan.span (by omega : 2≤n) (m.1 i u)
  have h : Rich (D i) j r k :=
    ⟨x,y,b _ ((m.1 i u).2 j).1 _ p,b _ ((m.1 i u).2 j).1 _ q⟩
  have each (l) (v : l∈S) : Rich (D l) j r k := by
    have z := m.2.1 l v i u
    unfold Rich
    rw [(z j).1,(z r).1,(z k).1]
    exact h
  exact ⟨S,D,j,r,k,g,w,fun l v => ⟨(f l v).1,(f l v).2,each l v⟩,
    volume a g (fun l v => ⟨(f l v).2,each l v⟩)⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTriVolume.many, #[`ForestTriEdges.lower,`StripTriCost.spec]),
      (`ForestTriVolume.volume, #[`ForestTriDisjoint.disjoint,`Finset.card_biUnion,`ForestTriVolume.many]),
      (`ForestTriVolume.forced, #[`ForestLateTriple.forced,`ForestTriGrowth.lower,
        `ForestTriSpan.span,`ForestTriVolume.volume])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestTriVolume
