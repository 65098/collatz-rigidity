import ForestTriVolume
import StripTriNetwork
import ForestTriRight
import ForestTriGrowth
import ForestTriEdges
import ForestTriDisjoint
import ForestTriSpan

namespace ForestLateClosed
open ForestGateFamily ForestLateTable StripTriNetwork GuardDualTable StripTriCost
open ForestTriVolume (Rich)
open Filter GateTest Finset Classical
variable {n : ℕ} {S : Finset ℕ} {D : ℕ → Data n}


theorem many (a : 5000≤n) (g : live S D) {i} (u : i∈S)
    {j r k : Fin (n+1)} (y : Rich (D i) j r k) :
    (2^(n/4)+1)^2 ≤ (slice (D i) j r k).card := by
  obtain ⟨b,l,x,z⟩ := y
  rw [pow_two]
  apply (Nat.mul_le_mul (Nat.succ_le_succ x) (Nat.succ_le_succ z)).trans
  exact ForestTriEdges.lower ⟨_,member g u j r k⟩ (stable a g u b l)

theorem other (a : 5000≤n) (g : live S D) {i : ℕ} (u : i∈S)
    {j r k : Fin (n+1)} {e : ℕ × ℕ} (v : e∈slice (D i) j r k)
    (ne : e≠((D i).z j,(D i).v k)) :
    ∃ (W : Finset ℕ) (F : ℕ → Data n), live W F ∧
      ForestTriUnique.Inside W F ((D i).h j) ((D i).h r) ((D i).h k) (StripTriGraph.code (D i) j r k) e ∧
      ¬ForestTriUnique.Inside S D ((D i).h j) ((D i).h r) ((D i).h k) (StripTriGraph.code (D i) j r k) e := by
  obtain ⟨W,F,t,p⟩ := again v
  exact ⟨W,F,t,p,ForestLateTriple.outside a g.1.1 u j r k ne⟩

noncomputable def rights (F : Data n) (j r k : Fin (n+1)) :=
  (slice F j r k).image Prod.snd

theorem count (a : 5000≤n) (g : live S D) {i} (u : i∈S)
    {j r k : Fin (n+1)} (y : Rich (D i) j r k) :
    2^(n/4)+1 ≤ (rights (D i) j r k).card := by
  obtain ⟨b,l,_,z⟩ := y
  have t := (stable a g u b l _ (member g u j r k)).1
  apply (Nat.succ_le_succ z).trans
  apply Nat.le_trans t
  apply card_le_card_of_injOn Prod.snd
  · exact fun _ h => mem_image_of_mem _ (mem_filter.mp h).1
  intro x f w m e
  exact Prod.ext ((mem_filter.mp f).2.trans (mem_filter.mp m).2.symm) e

theorem volume (a : 5000≤n) (g : live S D) {j r k : Fin (n+1)}
    (f : ∀ i∈S, Rich (D i) j r k) :
    S.card*(2^(n/4)+1) ≤ (S.biUnion fun i => rights (D i) j r k).card ∧
    S.card*(2^(n/4)+1)^2 ≤ (S.biUnion fun i => slice (D i) j r k).card := by
  have sep : Set.PairwiseDisjoint (S:Set ℕ) (fun i => rights (D i) j r k) :=
    fun i u l v ne => ForestTriRight.disjoint a g u v ne (f i u).1 (f i u).2.1
  have edges : Set.PairwiseDisjoint (S:Set ℕ) (fun i => slice (D i) j r k) := by
    intro i u l v ne
    exact disjoint_left.mpr fun _ x y => disjoint_left.mp (sep u v ne)
      (mem_image_of_mem Prod.snd x) (mem_image_of_mem Prod.snd y)
  constructor
  · rw [card_biUnion sep,← smul_eq_mul,← sum_const]
    exact sum_le_sum fun i u => count a g u (f i u)
  rw [card_biUnion edges,← smul_eq_mul,← sum_const]
  exact sum_le_sum fun i u => ForestLateClosed.many a g u (f i u)

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∃ (S : Finset ℕ) (D : ℕ → Data n) (j r k : Fin (n+1)),
      live S D ∧ 2^(97*height n/100) ≤ S.card ∧
      (∀ i∈S, Rich (D i) j r k) ∧
      S.card*(2^(n/4)+1) ≤ (S.biUnion fun i => rights (D i) j r k).card ∧
      S.card*(2^(n/4)+1)^2 ≤ (S.biUnion fun i => slice (D i) j r k).card := by
  apply ((StripTriNetwork.forced bad).and_eventually
    (ForestTriGrowth.lower.and (eventually_ge_atTop 5000))).mono
  rintro n ⟨⟨S,D,g⟩,b,a⟩
  have w := g.1.2.2
  obtain ⟨i,u⟩ := card_pos.mp ((Nat.two_pow_pos _).trans_le w)
  have m := g.1.1.1.1.1.1
  obtain ⟨j,r,k,x,y,p,q⟩ := ForestTriSpan.span (by omega : 2≤n) (m.1 i u)
  have h : Rich (D i) j r k :=
    ⟨x,y,b _ ((m.1 i u).2 j).1 _ p,b _ ((m.1 i u).2 j).1 _ q⟩
  have each (l) (v : l∈S) : Rich (D l) j r k := by
    have z := m.2.1 l v i u
    unfold Rich
    rw [(z j).1,(z r).1,(z k).1]
    exact h
  exact ⟨S,D,j,r,k,g,w,each,ForestLateClosed.volume a g each⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestLateClosed.many, #[`StripTriNetwork.stable, `StripTriNetwork.member, `ForestTriEdges.lower]),
      (`ForestLateClosed.other, #[`StripTriNetwork.again, `ForestLateTriple.outside]),
      (`ForestLateClosed.count, #[`StripTriNetwork.stable, `StripTriNetwork.member, `Finset.card_le_card_of_injOn]),
      (`ForestLateClosed.volume, #[`ForestTriRight.disjoint, `ForestLateClosed.count, `ForestLateClosed.many]),
      (`ForestLateClosed.forced, #[`StripTriNetwork.forced, `ForestTriSpan.span, `ForestTriGrowth.lower, `ForestLateClosed.volume])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestLateClosed
