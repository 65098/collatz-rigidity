import ForestDualWide
import ForestDualSelect
import IslandPortGateDense

namespace ForestDualPacking
open ForestDualWide ForestDualGate IslandPortGateDest IslandPortGateNormal
open StripGatePixel ForestGateFamily ForestGatePacking ForestGateUniversal
open GateTest FloorVisits CrossScale Clock24 IslandPortPostFork Filter Finset Classical
noncomputable section
def tags (n y : ℕ) (m z : ℕ → ℕ) (j : ℕ) :=
  phase j (bits n) (z j) (m j) (odds (prefixAt y j) (m j))

def stamped (n : ℕ) (T E : Finset ℕ) :=
  ∃ (y : ℕ) (I : Finset ℕ) (m z : ℕ → ℕ), I.card=n+1 ∧ T=I.image z ∧
    E=I.image (tags n y m z) ∧ Set.InjOn (tags n y m z) (I:Set ℕ) ∧
    (∀ j∈I, prefixAt y j ∈ StripGateDual.both j) ∧
    (∀ j∈I, prefixAt y j ∉ StripGateAvoid.loss StripGateCore.deleted j) ∧
    (∀ j∈I, (n+1)^6+1≤j ∧ j≤(n+2)^6 ∧ prefixAt y j∈IslandPortDigitGate.pool j ∧
      Landing (2^height n) (prefixAt y j) (z j) (m j) ∧ 0<m j ∧ m j≤6*j) ∧
    (∀ j∈I, ∀ k∈I, ∀ i t, run (prefixAt y j) i ≠ run ((prefixAt y k)+1) t) ∧
    ∀ j∈I, ∀ k∈I, k<j → ∀ i≤m j+extra n, ∀ t≤m k+extra n,
      run (prefixAt y j) i ≠ run (prefixAt y k) t

theorem forget {n : ℕ} {T E : Finset ℕ} (p : stamped n T E) : bundle n T := by
  obtain ⟨y,I,m,z,c,e,_,_,_,_,u⟩ := p
  exact ⟨y,I,m,z,c,e,u⟩

theorem chooseOne {n : ℕ} (a : 2^128≤n) {Z F : Finset ℕ} (p : Free n Z F) :
    ∃ T E : Finset ℕ, T⊆candidates n ∧ T.card=n+1 ∧ E.card=n+1 ∧
      Disjoint (T.image (dest n)) Z ∧ Disjoint E F ∧ stamped n T E ∧ ∀ z∈T, ready n z := by
  have a0 : 20≤n := by omega
  obtain ⟨y,J,c,f⟩ := p
  obtain ⟨I,u,l⟩ := le_card_iff_exists_subset_card.mp (show n+1≤J.card from c)
  have g (j) (v : j∈I) := f j (u v)
  have r (j) (v : j∈I) := ForestGatePaths.single a0 (g j v).1.1 (g j v).1.2 (g j v).2.1
  choose! m z h using r
  have w (j) (v : j∈I) := (g j v).2.2.2.2.2 (m j) (z j) (h j v).1
  have e (j) (v : j∈I) (k) (t : k∈I) (o : k<j) :=
    ForestGatePaths.apart a0 (g k t).1.1 (g j v).1.2 o (g j v).2.1 (g k t).2.1 (h j v).1 (h k t).1
  have ne (j) (v : j∈I) (k) (t : k∈I) (o : k<j) : z j≠z k := by
    rw [← (h j v).1.1,← (h k t).1.1]
    exact e j v k t o _ (Nat.le_add_right ..) _ (Nat.le_add_right ..)
  have ik : Set.InjOn z (I:Set ℕ) := by
    intro j v k t q
    rcases lt_trichotomy j k with b|b|b
    · exact (ne k t j v b q.symm).elim
    · exact b
    exact (ne j v k t b q).elim
  let R := tags n y m z
  have diff (j) (v : j∈I) (k) (t : k∈I) (o : k<j) : R j≠R k := by
    intro q
    have b : prefixAt y j%2^(k+1) = prefixAt y k :=
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : k+1≤j+1))
    have t1 := params a (g j v).1
    apply StripGateRepeat.distinct (y:=prefixAt y j) (p:=R j) o
      (Finset.mem_sdiff.mp (g j v).2.1).1 (by rw [b];exact (Finset.mem_sdiff.mp (g k t).2.1).1)
      (g j v).2.2.1 t1.1 (params a (g k t).1).1 ((show j/40≤j/20 by omega).trans (IslandPortGateLists.scale a (g j v).1).1)
    · exact ⟨z j,m j,(h j v).1,mem_singleton_self _⟩
    rw [b,q]
    exact ⟨z k,m k,(h k t).1,mem_singleton_self _⟩
  have ir : Set.InjOn R (I:Set ℕ) := by
    intro j v k t q
    rcases lt_trichotomy j k with b|b|b
    · exact (diff k t j v b q.symm).elim
    · exact b
    exact (diff j v k t b q).elim
  refine ⟨I.image z,I.image R,?_,(card_image_of_injOn ik).trans l,
    (card_image_of_injOn ir).trans l,?_,?_,⟨y,I,m,z,l,rfl,rfl,ir,(fun j v => (g j v).2.2.2.1),
      (fun j v => (g j v).2.2.2.2.1),?_,?_,e⟩,?_⟩
  · intro x s
    obtain ⟨j,v,rfl⟩ := mem_image.mp s
    exact mem_range.mpr (Nat.lt_succ_of_le (h j v).1.2.1)
  · apply disjoint_left.mpr
    intro x s
    obtain ⟨j,v,rfl⟩ := mem_image.mp s
    obtain ⟨j,mj,rfl⟩ := mem_image.mp v
    exact (w j mj).1.2
  · apply disjoint_left.mpr
    intro x s
    obtain ⟨j,v,rfl⟩ := mem_image.mp s
    exact (w j v).2
  · exact fun j v => ⟨(g j v).1.1,(g j v).1.2,(g j v).2.1,h j v⟩
  · intro j v k t i s
    have edge (k) (b : k∈I) :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp (g k b).2.1).1).1).1).2.2
    exact OrbitBoundary.disjoint (edge j v).1 (edge k t).2 i s

  intro x s
  obtain ⟨j,v,rfl⟩ := mem_image.mp s
  exact (w j v).1.1

def Packed (n R : ℕ) :=
  ∃ f g : ℕ → Finset ℕ,
    (∀ i<R, f i⊆candidates n ∧ (f i).card=n+1 ∧ (g i).card=n+1 ∧
      stamped n (f i) (g i) ∧ ∀ z∈f i, ready n z) ∧
    ∀ i<R, ∀ j<R, i≠j →
      Disjoint ((f i).image (dest n)) ((f j).image (dest n)) ∧ Disjoint (g i) (g j)

theorem dense {n R : ℕ} (p : Packed n R) : IslandPortGateDense.Dense n R := by
  obtain ⟨f,g,h,k⟩ := p
  refine ⟨f,?_,fun i a j b t => (k i a j b t).1⟩
  intro i a
  obtain ⟨s,c,_,b,r⟩ := h i a
  exact ⟨s,c,forget b,r⟩

theorem pack {n R : ℕ} (a : 2^128≤n)
    (v : ∀ Z F : Finset ℕ, Z.card≤R*(n+1) → F.card≤R*(n+1) → Free n Z F) :
    Packed n R := by
  let A := fun T E => T⊆candidates n ∧ stamped n T E ∧ ∀ z∈T, ready n z
  have h (Z F : Finset ℕ) (u : Z.card≤R*(n+1)) (e : F.card≤R*(n+1)) :
      ∃ T E : Finset ℕ, T.card=n+1 ∧ E.card=n+1 ∧ Disjoint (T.image (dest n)) Z ∧
        Disjoint E F ∧ A T E := by
    obtain ⟨T,E,s,b,c,d,f,g⟩ := chooseOne a (v Z F u e)
    exact ⟨T,E,b,c,d,f,s,g⟩
  obtain ⟨f,g,t,d⟩ := ForestDualSelect.select n R (dest n) A h
  refine ⟨f,g,?_,d⟩
  intro i l
  obtain ⟨b,c,s,k⟩ := t i l
  exact ⟨s,b,c,k⟩

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, Packed n (tight n) := by
  apply ((ForestDualWide.forced bad).and_eventually (eventually_ge_atTop (2^128))).mono
  exact fun _ h => pack h.2 h.1

theorem original (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, IslandPortGateDense.Dense n (tight n) :=
  (forced bad).mono fun _ h => dense h

end

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestDualPacking.forget, #[`ForestDualPacking.stamped]),
      (`ForestDualPacking.chooseOne, #[`ForestGatePaths.single,`ForestGatePaths.apart,
        `StripGateRepeat.distinct,`ForestDualGate.params,`IslandPortGateLists.scale,`OrbitBoundary.disjoint]),
      (`ForestDualPacking.dense, #[`ForestDualPacking.forget]),
      (`ForestDualPacking.pack, #[`ForestDualSelect.select,`ForestDualPacking.chooseOne]),
      (`ForestDualPacking.forced, #[`ForestDualWide.forced,`ForestDualPacking.pack]),
      (`ForestDualPacking.original, #[`ForestDualPacking.dense,`ForestDualPacking.forced])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestDualPacking
