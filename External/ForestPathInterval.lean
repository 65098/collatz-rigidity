import ForestSlotResult

namespace ForestPathInterval
open Finset

theorem bound {a M : ℕ} {C R : Finset ℕ} (A : 0<a) (P : 0<M)
    (H : ∀ b∈C,2^a<2*b ∧ b≤2^a ∧ b%M∈R) :
    C.card ≤ R.card*((2^(a-1)-1)/M+1) := by
  have _positive := P
  let L := 2^(a-1)+1
  have e : 2^a = 2^(a-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel A]
  have bounds (b) (B:b∈C) : L≤b ∧ b-L≤2^(a-1)-1 := by
    obtain ⟨l,r,_⟩ := H b B
    unfold L
    omega
  rw [←card_range ((2^(a-1)-1)/M+1),←card_product]
  apply card_le_card_of_injOn (fun b => (b%M,(b-L)/M))
  · intro b B
    exact mem_product.mpr ⟨(H b B).2.2,mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (bounds b B).2))⟩
  intro b B c D E
  obtain ⟨r,q⟩ := Prod.mk.inj E
  have l := (bounds b B).1
  have t := (bounds c D).1
  have g : Nat.ModEq M (b-L) (c-L) := by
    apply Nat.ModEq.add_left_cancel' L
    rw [Nat.add_sub_of_le l,Nat.add_sub_of_le t]
    exact r
  have f := Nat.mod_add_div (b-L) M
  rw [show (b-L)%M=(c-L)%M from g,q,Nat.mod_add_div] at f
  omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestPathInterval.bound, #[`Finset.card_le_card_of_injOn,`Nat.mod_add_div,`Nat.ModEq.add_left_cancel'])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestPathInterval
