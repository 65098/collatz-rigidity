import ForestPairUnique
import ForestPairShell
import ForestPairExact

namespace ForestPairClasses
open Classical Finset ForestPairResult ForestGateFamily

noncomputable def classes (u p z d k M : ℕ) :=
  (range (3^p)).filter fun w => Fits (u-d) p (p-k) M z w

theorem identify {n u p z w d j k l M N : ℕ} (P : p≤5*height n)
    (thin : 2*(2^(u-height n/3)*(5*height n+1))≤3^p)
    (D : height n/3≤d) (U : d≤u) (E : height n/3≤j) (V : j≤u)
    (F : Fits (u-d) p (p-k) M z w) (G : Fits (u-j) p (p-l) N z w) : d=j := by
  obtain ⟨e,o,a,h⟩ := ForestPairShell.shell P D U F
  obtain ⟨f,v,b,g⟩ := ForestPairShell.shell P E V G
  exact (ForestPairUnique.clock D E o v
    (ForestPairUnique.unique h g (by omega))).1

theorem total {n u p : ℕ} (P : p≤5*height n)
    (thin : 2*(2^(u-height n/3)*(5*height n+1))≤3^p)
    (z : ℕ) (J : Finset ℕ) (sub : J⊆Icc (height n/3) u) (k M : ℕ → ℕ) :
    (J.biUnion fun d => classes u p z d (k d) (M d)).card =
      ∑ d∈J,2*((limit (u-d) (p-k d) (M d)+1)/2) := by
  rw [card_biUnion]
  · refine sum_congr rfl fun d D => ?_
    obtain ⟨l,v⟩ := mem_Icc.mp (sub D)
    exact ForestPairExact.exactCount (ForestPairShell.small P l v thin)
  intro d D j E ne
  obtain ⟨l,v⟩ := mem_Icc.mp (sub D)
  obtain ⟨s,t⟩ := mem_Icc.mp (sub E)
  exact disjoint_left.mpr fun w W X => ne
    (identify P thin l v s t (mem_filter.mp W).2 (mem_filter.mp X).2)

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestPairClasses.identify, #[`ForestPairShell.shell,`ForestPairUnique.clock,`ForestPairUnique.unique]),
      (`ForestPairClasses.total, #[`ForestPairClasses.identify,`ForestPairExact.exactCount,
        `ForestPairShell.small,`Finset.card_biUnion])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestPairClasses
