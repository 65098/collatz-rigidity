import ForestBranchFrame

namespace ForestBranchResidue
open ForestBranchFrame Finset

def residues (a t:ℕ) (F:Frame) := (solutions t F).image fun v=>v%(2:ℤ)^a

theorem split (a t:ℕ) (F:Frame) :
    (residues (a+1) (t+1) F).card=(residues a t (child t F 0)).card+
      (residues a t (child t F 1)).card := by
  have rem (v b : ℤ) (h : 0≤b) (l : b<2) :
      (2*v+b)%2^(a+1)=2*(v%2^a)+b := by
    have p : 0<(2:ℤ)^a := by positivity
    have m := Int.emod_nonneg v p.ne'
    have n := Int.emod_lt_of_pos v p
    have eq : 2*v+b = 2*(v%2^a)+b+2^(a+1)*(v/2^a) := by
      rw [pow_succ]
      linarith only [Int.emod_add_mul_ediv v (2^a)]
    rw [eq,Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by rw [pow_succ];omega)
  have branch (u b : ℤ) (h : 0≤b) (l : b<2) :
      2*u+b∈residues (a+1) (t+1) F ↔ u∈residues a t (child t F b) := by
    constructor
    · intro I
      obtain ⟨v,V,e⟩ := mem_image.mp I
      have g : v=2*(v/2)+v%2 := by omega
      rw [g,rem _ _ (by omega) (by omega)] at e
      have c : v%2=b := by omega
      rw [c] at g
      exact mem_image.mpr ⟨v/2,(descend ..).mp (g ▸ V),by omega⟩
    intro I
    obtain ⟨v,V,rfl⟩ := mem_image.mp I
    exact mem_image.mpr ⟨2*v+b,(descend ..).mpr V,rem v b h l⟩
  exact ForestBranchSplit.split _ _ _ (fun u => by simpa using branch u 0 le_rfl (by decide))
    (fun u => branch u 1 (by decide) (by decide))

theorem base (t:ℕ) (F:Frame) : (residues 0 t F).card=min 1 (solutions t F).card := by
  rcases (solutions t F).eq_empty_or_nonempty with e|N
  · simp [residues,e]
  have eq : residues 0 t F={0} := by
    ext v
    simp only [residues,mem_image,pow_zero,Int.emod_one,mem_singleton]
    obtain ⟨x,X⟩ := N
    exact ⟨fun ⟨_,_,h⟩ => h.symm,fun h => ⟨x,X,h.symm⟩⟩
  rw [eq,card_singleton,min_eq_left (card_pos.mpr N)]

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestBranchResidue.split, #[`ForestBranchFrame.descend,`ForestBranchSplit.split]),
      (`ForestBranchResidue.base, #[`Finset.card_singleton,`Finset.card_pos])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestBranchResidue
