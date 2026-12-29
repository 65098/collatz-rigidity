import ForestGateHistory
import ForestGatePaths
import ForestGateKept
import Proofs.OrbitBoundary

namespace ForestGateFamily
open ForestGateKept ForestGatePaths FloorVisits IslandPortDigitGate GateTest CrossScale
open Filter Finset Classical
abbrev Book := ℕ → ℕ → Finset ℕ
def prefixAt (y j : ℕ) := y%2^(j+1)
def height (n : ℕ) := (n+1)^6/10
def extra (n : ℕ) := (n+1)^6/100

def family (Z : Book) (n : ℕ) : Prop :=
  ∃ (y : ℕ) (T : Finset ℕ), n<T.card ∧
    (∀ j∈T, (n+1)^6+1≤j ∧ j≤(n+2)^6 ∧ prefixAt y j∈P Z j ∧
      ∃ m z, Landing (2^height n) (prefixAt y j) z m ∧ 0<m ∧ m≤6*j ∧
        z∉Z j (height n)) ∧
    (∀ j∈T, ∀ k∈T, ∀ i t, run (prefixAt y j) i ≠ run ((prefixAt y k) + 1) t) ∧
    ∀ j∈T, ∀ k∈T, k<j → ∀ m t z v,
      Landing (2^height n) (prefixAt y j) z m →
      Landing (2^height n) (prefixAt y k) v t →
      ∀ i≤m+extra n, ∀ r≤t+extra n, run (prefixAt y j) i ≠ run (prefixAt y k) r

theorem edgeSub (Z : Book) (j : ℕ) : P Z j ⊆ IslandPortLowShare.edge j :=
  (ForestGateKept.sub Z j).trans (sdiff_subset.trans
    ((filter_subset _ _).trans (filter_subset _ _)))

theorem forced {Z : Book} (s : ForestGateTrim.Small Z)
    (bad : ∃ x, 0<x ∧ ¬Converges x) : ∃ᶠ n in atTop, family Z n := by
  have ns : ¬ Summable (StripGateClock.scaled (P Z)) := by
    obtain ⟨x,a,b⟩ := bad
    exact fun h => b ((ForestGateKept.criterion s).mpr h x a)
  apply ((ForestGateHistory.often (edgeSub Z) ns).and_eventually (eventually_ge_atTop 20)).mono
  rintro n ⟨⟨y,T,c,h⟩,a⟩
  refine ⟨y,T,c,?_,?_,?_⟩
  · intro j e
    obtain ⟨l,u,p⟩ := h j e
    obtain ⟨m,z,g,w,t⟩ := single a l u (ForestGateKept.sub Z j p)
    obtain ⟨_,_,d,f,_⟩ := ForestGatePaths.size a l u
    exact ⟨l,u,p,m,z,g,w,t,avoid p d f g⟩
  · intro j e k f i t
    exact OrbitBoundary.disjoint (mem_filter.mp (edgeSub Z j (h j e).2.2)).2.2.1
      (mem_filter.mp (edgeSub Z k (h k f).2.2)).2.2.2 i t
  intro j e k f l m t z v p q
  exact apart a (h k f).1 (h j e).2.1 l
    (ForestGateKept.sub Z j (h j e).2.2) (ForestGateKept.sub Z k (h k f).2.2) p q

theorem sufficient {Z : Book} (s : ForestGateTrim.Small Z)
    (h : ∀ᶠ n in atTop, ¬family Z n) : ∀ x, 0<x → Converges x := by
  intro x l
  by_contra b
  obtain ⟨n,p,q⟩ := ((forced s ⟨x,l,b⟩).and_eventually h).exists
  exact q p

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestGateFamily.edgeSub, #[`ForestGateKept.sub]),
      (`ForestGateFamily.forced, #[`ForestGateHistory.often, `ForestGateKept.criterion,
        `ForestGatePaths.single, `ForestGatePaths.apart, `OrbitBoundary.disjoint]),
      (`ForestGateFamily.sufficient, #[`ForestGateFamily.forced])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestGateFamily
