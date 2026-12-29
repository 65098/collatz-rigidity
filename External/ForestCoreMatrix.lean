import ForestCoreSync
import StripGateDegree

namespace ForestCoreMatrix
open GuardDualTable GuardDualSync ForestGateFamily ForestGateUniversal ForestDualTriple
open ForestDualGate ForestDualWitness ForestDualPacking StripGateDual
open GateTest Finset Classical Filter IslandPortGateDest
noncomputable section
variable {n : ℕ}

def Deep (D : Data n) := ∀ j k, D.h k < D.h j →
  (D.z j,D.v k) ∈ StripGateCore.core n (D.h j) (D.h k)

theorem readRow (a : 2^128≤n) {T E V : Finset ℕ} (w : Witness n T E V) :
    ∃ D : Data n, Ok D ∧ Deep D ∧ ∀ j,D.z j∈T ∧ GuardDualTable.first D j∈E ∧ D.v j∈V := by
  obtain ⟨y,I,m,z,r,v,t,rfl,c,rfl,rfl,_,b,keep,_⟩ := w
  let f := I.orderEmbOfFin c
  let D : Data n := ⟨y,f,m ∘ f,t ∘ f,z ∘ f,v ∘ f⟩
  have L (j) : f j∈I := I.orderEmbOfFin_mem c j
  refine ⟨D,⟨f.injective,?_⟩,?_,fun j =>
    ⟨mem_image_of_mem z (L j),mem_image_of_mem (tags n y m z) (L j),mem_image_of_mem v (L j)⟩⟩
  · intro j
    obtain ⟨g,b,l,⟨i,k,u,V,q,_,d,_,e,_⟩,s,h,B,_⟩ := b _ (L j)
    have eq := ForestGatePaths.time l q
    have ez := ForestGateFiber.unique l q
    rw [← eq] at d
    rw [← ez] at e
    exact ⟨g,b,l,s,d,h,e,B⟩

  intro j k l
  have J := b _ (L j)
  have K := b _ (L k)
  have e : prefixAt (prefixAt y (f j)) (f k)=prefixAt y (f k) :=
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.succ_le_succ l.le))
  have clean : prefixAt y (f j) ∈ ForestCoreFilter.clean both (f j) :=
    mem_sdiff.mpr ⟨mem_inter.mpr ⟨J.2.1,J.2.1⟩,keep _ (L j)⟩
  apply ForestCoreFilter.inside clean J.1 (by omega) K.1 l
  exact ⟨J.2.1,by rw [e];exact K.2.1,_,_,J.2.2.1,by rw [e];exact K.2.2.2.2.1⟩

theorem table (large : 2^128≤n) {N : ℕ} (w : Triple n N) :
    ∃ D : ℕ → Data n, (∀ i<N, Ok (D i) ∧ Deep (D i)) ∧ ∀ i<N,∀ k<N,i≠k → apart (D i) (D k) := by
  obtain ⟨f,g,k,a,b⟩ := w
  letI : Nonempty (Data n) := ⟨⟨0,0,0,0,0,0⟩⟩
  choose! D R using fun i v => readRow large (a i v).2.2.2.2.2.2
  refine ⟨D,fun i v => ⟨(R i v).1,(R i v).2.1⟩,?_⟩
  intro i u j v h l m
  obtain ⟨A,B,C⟩ := b i u j v h
  obtain ⟨x,y,z⟩ := (R i u).2.2 l
  obtain ⟨X,Y,Z⟩ := (R j v).2.2 m
  exact ⟨fun e => disjoint_left.mp A (mem_image_of_mem _ x) (e.symm ▸ mem_image_of_mem _ X),
    fun e => disjoint_left.mp B y (e.symm ▸ Y),fun e => disjoint_left.mp C z (e.symm ▸ Z)⟩
theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∃ (S : Finset ℕ) (D : ℕ → Data n), Matrix S D ∧
      (∀ i∈S, Deep (D i)) ∧ 2^bits n < (S.card+1)*2^fee n := by
  apply ((ForestDualTriple.forced bad).and_eventually (eventually_ge_atTop (2^128))).mono
  rintro n ⟨g,a⟩
  obtain ⟨D,h,q⟩ := ForestCoreMatrix.table a g
  obtain ⟨S,u,m,l⟩ := ForestCoreSync.extract D (fun i v => (h i v).1) q
  exact ⟨S,D,m,fun i v => (h i (mem_range.mp (u v))).2,GuardDualSync.budget a l⟩

theorem common {S : Finset ℕ} {D : ℕ → Data n} (m : Matrix S D)
    (d : ∀ i∈S, Deep (D i)) {i : ℕ} (u : i∈S) {j k : Fin (n+1)}
    (l : (D i).h k < (D i).h j) :
    (S.image fun r => ((D r).z j,(D r).v k)) ⊆ StripGateCore.core n ((D i).h j) ((D i).h k) := by
  intro p v
  obtain ⟨r,w,rfl⟩ := mem_image.mp v
  have a := (m.2.1 i u r w j).1
  have b := (m.2.1 i u r w k).1
  rw [a,b] at l ⊢
  exact d r w j k l

open StripGateCore in
theorem volume {S : Finset ℕ} {D : ℕ → Data n} (m : Matrix S D)
    (d : ∀ i∈S, Deep (D i)) {i : ℕ} (u : i∈S) {j k : Fin (n+1)}
    (l : (D i).h k < (D i).h j) :
    S.card*(degree n ((D i).h j) ((D i).h k)+1) ≤ (core n ((D i).h j) ((D i).h k)).card := by
  let h := (D i).h j
  let b := (D i).h k
  let F := fun r => StripGateCore.row (core n h b) Prod.fst ((D r).z j,(D r).v k)
  have dis : Set.PairwiseDisjoint (S:Set ℕ) F := by
    intro r p t q e
    apply disjoint_left.mpr
    intro y a c
    exact e ((ForestCoreSync.matching m j k).1 p q
      ((mem_filter.mp a).2.symm.trans (mem_filter.mp c).2))
  have sub : S.biUnion F ⊆ core n h b := by
    intro x g
    obtain ⟨r,_,v⟩ := mem_biUnion.mp g
    exact (mem_filter.mp v).1
  apply le_trans _ (card_le_card sub)
  rw [card_biUnion dis,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro r p
  exact ((dense n h b).2.1 _ (common m d u l (mem_image_of_mem _ p))).1

end

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestCoreMatrix.readRow, #[`ForestCoreFilter.inside, `ForestDualWitness.Witness]),
      (`ForestCoreMatrix.table, #[`ForestCoreMatrix.readRow]),
      (`ForestCoreMatrix.forced, #[`ForestCoreMatrix.table, `ForestCoreSync.extract, `GuardDualSync.budget, `ForestDualTriple.forced]),
      (`ForestCoreMatrix.common, #[`GuardDualSync.Matrix, `ForestCoreMatrix.Deep]),
      (`ForestCoreMatrix.volume, #[`ForestCoreMatrix.common, `StripGateCore.dense, `ForestCoreSync.matching])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestCoreMatrix
