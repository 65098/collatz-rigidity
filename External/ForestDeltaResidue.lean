import ForestPathImage

namespace ForestDeltaResidue
open ForestPathImage Finset

def joint (d m z : ℕ) := (residues d m).filter fun b => (b+z)%3^(m+1)∈residues d m

theorem cap {a d m z : ℕ} {W:Finset ℕ} {f:ℕ→ℕ} (A:0<a) (I:Set.InjOn f W)
    (H:∀ q∈W,2^a<2*f q ∧ f q≤2^a ∧ f q%3^(m+1)∈residues d m ∧
      (f q+z)%3^(m+1)∈residues d m) :
    W.card ≤ (joint d m z).card*((2^(a-1)-1)/3^(m+1)+1) := by
  rw [←card_image_of_injOn I]
  apply ForestPathInterval.bound A (by positivity)
  intro b B
  obtain ⟨q,Q,rfl⟩ := mem_image.mp B
  obtain ⟨l,u,r,s⟩ := H q Q
  exact ⟨l,u,mem_filter.mpr ⟨r,by rwa [Nat.mod_add_mod]⟩⟩

theorem one {z : ℕ} (h : (joint 1 0 z).Nonempty) : z%3=0 := by
  obtain ⟨b,B⟩ := h
  obtain ⟨a,c⟩ := mem_filter.mp B
  have e : residues 1 0 = {1} := by decide
  rw [e,mem_singleton] at a c
  norm_num at c
  omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestDeltaResidue.cap, #[`ForestPathInterval.bound,`Finset.card_image_of_injOn]),
      (`ForestDeltaResidue.one, #[`ForestPathImage.residues,`Finset.mem_filter])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestDeltaResidue
