import ForestPathDrop
import ForestPathCode
import ForestPathInterval

namespace ForestPathImage
open Clock24 CrossScale Finset FloorVisits ForestPathCode

def paths (d m : ℕ) := (range (2^d)).filter fun i =>
  odds i d=m ∧ ∀ j<d,3^(m-odds i j)<2^(d-j)

def residues (d m : ℕ) := (paths d m).image (code d m)

theorem hit {a z b d m : ℕ} (D : 0<d) (L : Landing (2^a) z b d)
    (O : odds z d=m) (H : z%3=2) :
    2^a<2*b ∧ b≤2^a ∧ b%3^(m+1)∈residues d m := by
  have g := L.2.2 (d-1) (by omega)
  rw [(ForestSlotEnd.strip D L.1 L.2.1 g O).1] at g
  refine ⟨g,L.2.1,mem_image.mpr ⟨z%2^d,?_,?_⟩⟩
  · have P (j) (J:j≤d) := (ForestMixedPrefix.prefix (x:=z%2^d) (y:=z) (r:=d)
      (Nat.mod_mod ..) j J).1
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),(P d le_rfl).trans O,?_⟩
    intro j J
    rw [P j J.le,←O]
    exact ForestPathDrop.drop L j J
  · rw [←ForestPathCode.exactCode H O,L.1]

theorem cap {a d m : ℕ} {C : Finset ℕ} (A : 0<a) (D : 0<d) (z : ℕ→ℕ)
    (H : ∀ b∈C,Landing (2^a) (z b) b d ∧ odds (z b) d=m ∧ z b%3=2) :
    C.card ≤ (residues d m).card*((2^(a-1)-1)/3^(m+1)+1) :=
  ForestPathInterval.bound A (by positivity) fun b I =>
    hit D (H b I).1 (H b I).2.1 (H b I).2.2

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestPathImage.hit, #[`ForestPathDrop.drop,`ForestSlotEnd.strip,`ForestMixedPrefix.prefix,`ForestPathCode.exactCode]),
      (`ForestPathImage.cap, #[`ForestPathInterval.bound,`ForestPathImage.hit])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestPathImage
