import ForestPhaseBox
import ForestPhaseIntersection

namespace ForestPhaseCommon
open Finset Clock24 CrossScale FloorVisits ForestPhaseBox ForestPhaseLift

def low (r p i:ℕ) := phase r p i+(3^(p-odds i r)-2^(p-odds i r))
def high (r u p i:ℕ) := phase r p i+2^(u-r)*(p-odds i r)/3

theorem common {r u p a:ℕ} {A V J:Finset ℕ} {Q:ℕ→ℕ} (R:r≤u)
    (L:∀ x∈A,Landing (2^a) x (run x u) u ∧ odds x u=p)
    (H:∀ x∈A,x/2^r=Q (run x u)) (N:J.Nonempty)
    (E:∀ z∈V,∀ i∈J,∃ y∈A,y%2^r=i ∧ run y u=z) :
    (V.image fun z=>z%3^p).card ≤ J.inf' N (high r u p)+1-J.sup' N (low r p) := by
  apply ForestPhaseIntersection.bound (s:=u-r) (K:=Key Q r u p) N
  · intro z Z i I
    obtain ⟨y,Y,rfl,rfl⟩ := E z Z i I
    obtain ⟨e,b,c⟩ := edge R (L y Y).1 (L y Y).2 (H y Y)
    have m := DeepFork.shadow (y%2^r) (y/2^r) r
    rw [Nat.mod_add_div] at m
    unfold low high
    rw [←m.1,phase_congr (p:=p) (Nat.mod_mod y (2^r))]
    omega
  · intro z Z
    obtain ⟨i,I⟩ := N
    obtain ⟨y,Y,_,rfl⟩ := E z Z i I
    obtain ⟨e,_,_,v⟩ := ForestPhaseLift.lift (L y Y).1 (L y Y).2 R
    rw [H y Y] at v
    have g : 2^(u-r)*run y u=Key Q r u p (run y u)+3^p*Q (run y u) := by
      unfold Key
      omega
    rw [g]
    exact Nat.add_mul_mod_self_left _ _ _

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestPhaseCommon.common, #[`ForestPhaseBox.edge,`ForestPhaseLift.lift,`ForestPhaseIntersection.bound])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestPhaseCommon
