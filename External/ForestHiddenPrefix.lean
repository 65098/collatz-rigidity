import ForestHiddenBlock

namespace ForestHiddenPrefix
open GuardDualSlope Finset StripPoolSample StripPoolAfter StripPoolPolicy StripPoolBlind
open IslandPortRatioPoolWord IslandPortRatioOrdered ForestPoolPairs
variable {n : ℕ} {pol : Policy n} {f : ℕ → Sample n} {E : Finset ℕ} {y : ℕ}

def RowsAt (f : ℕ → Sample n) (y : ℕ) (E : Finset ℕ) (r : ℕ → ℕ) :=
  (∀ i∈E, r i∈rows (F f i) ∧ word (atRow (F f i) (r i))=y ∧ (pivot (f i).1,r i)∉(f i).2) ∧
  ∀ i∈E,∀ k∈E,∀ j b,out (atRow (F f i) (r i)) j b=out (atRow (F f k) (r k)) j b

theorem earlier (a : 2^128≤n) (o : Ordered (count n) (Done pol) f)
    (s : E⊆range (count n)) (h : Hidden f y E) :
    ∃ r, RowsAt f y E r ∧ ∀ i∈E, ∀ k ≤ i, ∀ j b, ∀ z∈lot (f k),
      Strong n z (out (atRow (F f i) (r i)) j b) := by
  obtain ⟨r,p,q⟩ := h
  refine ⟨r,⟨fun i u => ⟨(p i u).1,(p i u).2.1,(p i u).2.2.1⟩,q⟩,?_⟩
  intro i u k l j b z v
  rcases l.eq_or_lt with rfl|lt
  · exact (p k u).2.2.2 j b z v
  have m := mem_range.mp (s u)
  have d := (o.1 i m).1
  exact o.2 i m k lt z v _ (IslandPortRatioLot.allRows a d
    (v:=pivot (f i).1) (x:=r i) (peerReal d.1).2.2 (mem_erase.mp (p i u).1).2 j b)

theorem uniform (a : 2^128≤n) (o : Ordered (count n) (Done pol) f)
    (s : E⊆range (count n)) (h : Hidden f y E) (ne : E.Nonempty) :
    ∃ r, RowsAt f y E r ∧ ∀ i∈E, ∀ k≤E.max' ne, ∀ j b, ∀ z∈lot (f k),
      Strong n z (out (atRow (F f i) (r i)) j b) := by
  obtain ⟨r,p,q⟩ := earlier a o s h
  refine ⟨r,p,?_⟩
  intro i u k l j b z v
  rw [p.2 i u _ (max'_mem E ne) j b]
  exact q _ (max'_mem E ne) k l j b z v

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestHiddenPrefix.earlier, #[`StripPoolBlind.Hidden, `IslandPortRatioLot.allRows,
        `StripPoolPolicy.peerReal, `IslandPortRatioOrdered.Ordered]),
      (`ForestHiddenPrefix.uniform, #[`ForestHiddenPrefix.earlier, `Finset.max'_mem])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestHiddenPrefix
