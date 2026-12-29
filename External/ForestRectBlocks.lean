import ForestTriBlock
import ForestCoreSync

namespace ForestRectBlocks
open GuardDualTable ForestGateFamily StripRectThrough StripTriGraph Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ}

def Block (F : Data n) (j r k : Fin (n+1)) (z : ℕ) (A : Finset ℕ) :=
  ∃ (W : Finset ℕ) (E : ℕ → Data n), ready W E ∧ ∃ l∈W, ∃ J M K,
    (E l).h J=F.h j ∧ (E l).h M=F.h r ∧ (E l).h K=F.h k ∧
    code (E l) J M K=code F j r k ∧ (E l).z J=z ∧ A=W.image (fun b => (E b).z J)

theorem packing (a : 5000≤n) (w : Box F j r k L R) (o : F.h r<F.h j) :
    ∃ A : ℕ → Finset ℕ, (∀ z∈L, Block F j r k z (A z)) ∧
      Set.PairwiseDisjoint (L:Set ℕ) A ∧
      n.sqrt * 2^(97*height n/100) ≤ (L.biUnion A).card := by
  have pick (z) (t : z∈L) : ∃ A, Block F j r k z A := by
    obtain ⟨W,E,g,l,u,J,M,K,p,q,s,c,e,_⟩ := sameCells w t w.2.1
    exact ⟨_,W,E,g,l,u,J,M,K,p,q,s,c,e,rfl⟩
  choose! A h using pick
  have d : Set.PairwiseDisjoint (L:Set ℕ) A := by
    intro x u y v ne
    obtain ⟨W,E,g,l,b,J,M,K,p,q,_,c,e,t⟩ := h x u
    obtain ⟨U,D,f,i,z,I,N,H,P,Q,_,C,Y,T⟩ := h y v
    change Disjoint (A x) (A y)
    rw [t,T]
    exact ForestTriBlock.apart a g.1.1.1 f.1.1.1 b z (q.trans_lt (o.trans_eq p.symm))
      (p.trans P.symm) (q.trans Q.symm) (congrArg (fun s : Code => s.1.1) (c.trans C.symm))
      (congrArg Prod.snd (c.trans C.symm)) (by rw [e,Y];exact ne)
  refine ⟨A,h,d,?_⟩
  rw [card_biUnion d,← w.2.2.1,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x u
  obtain ⟨W,E,g,l,b,J,M,K,_,_,_,_,_,t⟩ := h x u
  rw [t,card_image_of_injOn (ForestCoreSync.matching g.1.1.1.1.1.1.1 J J).1]
  exact g.1.1.2.2
end
open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestRectBlocks.packing, #[`StripRectThrough.sameCells,`ForestTriBlock.apart,
          `ForestCoreSync.matching,`Finset.card_biUnion,`Finset.card_image_of_injOn])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestRectBlocks
