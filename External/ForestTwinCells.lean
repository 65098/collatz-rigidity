import ForestTwinShift

namespace ForestTwinCells
open ForestTwinShift Finset

local instance (x y s l : ℕ) : Decidable (Meet x y s l) := by
  unfold Meet
  infer_instance

def cells (x y s l : ℕ) := (range (2^s)).filter fun v => Meet (x+v) (y+v) s l

theorem mem (x y q s l : ℕ) : q%2^s∈cells x y s l ↔ Meet (x+q) (y+q) s l := by
  rw [cells,mem_filter,mem_range,and_iff_right (Nat.mod_lt _ (Nat.two_pow_pos _)),
    ←ForestTwinShift.shift _ _ _ _ (q/2^s),add_assoc,add_assoc,Nat.mod_add_div]

theorem lift {x y s l h : ℕ} (H : s≤h) :
    ((range (2^h)).filter fun q => q%2^s∈cells x y s l).card=(cells x y s l).card*2^(h-s) := by
  have split : 2^s*2^(h-s)=2^h := by rw [←pow_add,Nat.add_sub_of_le H]
  rw [←card_range (2^(h-s)),←card_product]
  apply card_bij (fun q _ => (q%2^s,q/2^s))
  · intro q Q
    obtain ⟨a,b⟩ := mem_filter.mp Q
    refine mem_product.mpr ⟨b,mem_range.mpr ?_⟩
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),mul_comm,split]
    exact mem_range.mp a
  · intro q _ v _ e
    obtain ⟨a,b⟩ := Prod.mk.inj e
    simpa only [a,b,Nat.mod_add_div] using (Nat.mod_add_div q (2^s)).symm
  · rintro ⟨v,k⟩ Q
    obtain ⟨a,b⟩ := mem_product.mp Q
    have V := mem_range.mp (mem_filter.mp a).1
    have K := mem_range.mp b
    have e : (v+2^s*k)%2^s=v := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt V]
    refine ⟨v+2^s*k,mem_filter.mpr ⟨mem_range.mpr ?_,by rwa [e]⟩,Prod.ext e ?_⟩
    · rw [←split]
      exact lt_of_lt_of_le (show v+2^s*k<2^s*(k+1) by rw [Nat.mul_succ];omega)
        (Nat.mul_le_mul_left _ K)
    · change (v+2^s*k)/2^s=k
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt V,zero_add]

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTwinCells.mem, #[`ForestTwinShift.shift,`Nat.mod_add_div]),
      (`ForestTwinCells.lift, #[`Finset.card_bij,`Nat.mod_add_div])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext,`Quot.sound,`Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTwinCells
