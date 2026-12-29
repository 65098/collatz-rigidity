import ForestGateUniversal
import ForestTracePack

namespace ForestGatePacking
open ForestGateFamily ForestGateUniversal Finset FloorVisits IslandPortDigitGate
open CrossScale IslandPortPostFork GateTest Classical Filter
noncomputable section

def bundle (n : ℕ) (T : Finset ℕ) :=
  ∃ (y : ℕ) (I : Finset ℕ) (m z : ℕ → ℕ), I.card=n+1 ∧ T=I.image z ∧
    (∀ j∈I, (n+1)^6+1≤j ∧ j≤(n+2)^6 ∧ prefixAt y j∈pool j ∧
      Landing (2^height n) (prefixAt y j) (z j) (m j) ∧ 0<m j ∧ m j≤6*j) ∧
    (∀ j∈I, ∀ k∈I, ∀ i t, run (prefixAt y j) i ≠ run ((prefixAt y k)+1) t) ∧
    ∀ j∈I, ∀ k∈I, k<j → ∀ i≤m j+extra n, ∀ t≤m k+extra n,
      run (prefixAt y j) i ≠ run (prefixAt y k) t

def candidates (n : ℕ) := range (2^height n+1)
def copies (n : ℕ) := 2^((n+1)^6/40)

theorem pick {n : ℕ} {Z : Finset ℕ} (a : Wide n Z) :
    ∃ T ⊆ candidates n, T.card=n+1 ∧ Disjoint T Z ∧ bundle n T := by
  obtain ⟨y,J,b,h,c,d⟩ := a
  obtain ⟨I,s,l⟩ := le_card_iff_exists_subset_card.mp (show n+1≤J.card from b)
  have v (j) (u : j∈I) := (h j (s u)).2.2.2
  choose! m z f using v
  have g (j) (u : j∈I) (k) (w : k∈I) (p : k<j) :=
    d j (s u) k (s w) p _ _ _ _ (f j u).1 (f k w).1
  have ne (j) (u : j∈I) (k) (w : k∈I) (p : k<j) : z j ≠ z k := by
    rw [← (f j u).1.1,← (f k w).1.1]
    exact g j u k w p _ (Nat.le_add_right ..) _ (Nat.le_add_right ..)
  refine ⟨I.image z,?_,?_,?_,y,I,m,z,l,rfl,?_,fun j u k w => c _ (s u) _ (s w),g⟩
  · intro x e
    obtain ⟨j,u,rfl⟩ := mem_image.mp e
    exact mem_range.mpr (Nat.lt_succ_of_le (f j u).1.2.1)
  · rw [card_image_of_injOn,l]
    intro j u k w e
    rcases lt_trichotomy j k with a|a|a
    · exact (ne k w j u a e.symm).elim
    · exact a
    exact (ne j u k w a e).elim
  · apply disjoint_left.mpr
    intro x e
    obtain ⟨j,u,rfl⟩ := mem_image.mp e
    exact (f j u).2.2.2
  intro j u
  obtain ⟨a,b,p,_⟩ := h j (s u)
  exact ⟨a,b,p,(f j u).1,(f j u).2.1,(f j u).2.2.1⟩

def packed (n : ℕ) : Prop :=
  ∃ f : ℕ → Finset ℕ, (∀ i<copies n, f i⊆candidates n ∧ (f i).card=n+1 ∧ bundle n (f i)) ∧
    ∀ i<copies n, ∀ j<copies n, i≠j →
      Disjoint ((f i).biUnion (trace (extra n+1))) ((f j).biUnion (trace (extra n+1)))

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) : ∃ᶠ n in atTop, packed n := by
  apply ((ForestGateUniversal.forced bad).and_eventually ForestGateCapacity.pack).mono
  rintro n ⟨h,c⟩
  exact ForestTracePack.pack (fun Z b => pick (h Z b)) c

end
open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestGatePacking.pick, #[`ForestGateUniversal.Wide, `ForestGatePacking.bundle,
        `Finset.card_image_of_injOn]),
      (`ForestGatePacking.forced, #[`ForestGateUniversal.forced, `ForestGateCapacity.pack,
        `ForestTracePack.pack, `ForestGatePacking.pick])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestGatePacking
