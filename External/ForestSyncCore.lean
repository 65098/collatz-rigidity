import ForestSyncRoom
namespace ForestSyncCore
open ForestGateFamily IslandPortRatioLotDual StripPoolSample GuardDualTable
open Clock24 CrossScale Finset Classical ForestLotShare StripPoolPolicy
open ForestLotDescent StripPoolShieldHistory StripPoolOnline IslandPortRatioLotShield Filter GateTest
open GuardLinkMergeArm GuardLinkMergeCode GuardLinkFlowReal
noncomputable section
variable {n : ℕ} {f : ℕ → Sample n} {S : Finset ℕ} {D : ℕ → Data n}

def Rich (U : Finset ℕ) (D : ℕ → Data n) :=
  ∀ v∈U,∃ W⊆U,v∈W ∧ 2^(78*height n/1000)<W.card ∧ ∃ t : Times n,
    ∀ i∈W,∀ j∈W,Together (D i) (D j) t

theorem rich (a : 2^128≤n) (h : Bundle f S D) :
    ∃ U⊆S,2^(988*height n/1000)<U.card ∧ Rich U D := by
  obtain ⟨V,s,l,g⟩ := rows a h
  have ex (i) (I : i∈V) (j : Fin (n+1)) (b : Bool) := hit (g i I) j b
  choose! T r using ex
  let F := fun i => GuardLinkMergeCode.key (D i) (T i)
  let Y := fun (_ : Unit) i => (Fintype.equivFin (Key n) (F i)).val
  have bill := ForestSyncRoom.budget a V (h.1.symm.trans_le l)
  obtain ⟨U,d,big,good⟩ := ForestFiberCore.core V Y (Fintype.card (Key n))
    (2^(78*height n/1000)) (r:=2^(988*height n/1000))
    (fun _ i _ => (Fintype.equivFin (Key n) (F i)).isLt.le) (by simpa using bill)
  refine ⟨U,d.trans s,big,?_⟩
  intro v A
  let W := U.filter fun i => Y () i=Y () v
  have sub : W⊆U := filter_subset ..
  have ok (i) (I : i∈U) := (h.2.1 i (s (d I))).2.1
  have pair (i) (I : i∈W) := GuardLinkMergeCode.decode a (ok v A) (ok i (sub I))
    (r v (d A)) (r i (d (sub I)))
    ((Fintype.equivFin (Key n)).injective (Fin.ext (mem_filter.mp I).2.symm))
  refine ⟨W,sub,mem_filter.mpr ⟨A,rfl⟩,good () v A,T v,?_⟩
  · intro i I j J
    have e := pair i I
    have d := pair j J
    refine ⟨?_,e.2.1.symm.trans d.2.1,?_⟩
    · intro k
      obtain ⟨a,b,c,f,g⟩ := e.1 k
      obtain ⟨u,m,l,x,y⟩ := d.1 k
      exact ⟨a.symm.trans u,b.symm.trans m,c.symm.trans l,f.symm.trans x,g.symm.trans y⟩
    intro k b
    obtain ⟨_,l,y,o⟩ := e.2.2 k b
    obtain ⟨_,m,z,p⟩ := d.2.2 k b
    exact ⟨l,m,y.symm.trans z,o.symm.trans p⟩
end

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestSyncCore.rich, #[`ForestLotDescent.rows, `GuardLinkMergeArm.hit,
        `ForestSyncRoom.budget, `ForestFiberCore.core, `GuardLinkMergeCode.decode])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestSyncCore
