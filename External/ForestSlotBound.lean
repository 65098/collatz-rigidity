import ForestSlotEnd
import ForestSlotCap

namespace ForestSlotBound
open Clock24 CrossScale Finset

theorem bound {a d m : ℕ} {C : Finset ℕ} (z : ℕ→ℕ) (D : 0<d)
    (H : ∀ b∈C,run (z b) d=b ∧ b≤2^a ∧ odds (z b) d=m ∧ z b%3=2 ∧ 2^a<run (z b) (d-1)) :
    C.card ≤ (d-1).choose m*(2^a/3^(m+1)+1) := by
  have endStep (b) (B : b∈C) := ForestSlotEnd.strip D (H b B).1 (H b B).2.1
    (H b B).2.2.2.2 (H b B).2.2.1
  have step (b) (B : b∈C) : 2*b=run (z b%2^(d-1)) (d-1)+3^m*(z b/2^(d-1)) := by
    have w := DeepFork.shadow (z b%2^(d-1)) (z b/2^(d-1)) (d-1)
    rw [Nat.mod_add_div,(endStep b B).1,(endStep b B).2] at w
    exact w.2.trans (by rw [←w.1])
  have count : ((range (2^(d-1))).filter fun i => odds i (d-1)=m).card=(d-1).choose m := by
    rw [card_filter]
    simpa only [GuardSourceBinomial.delta,pow_zero,one_mul,zero_add,odds.eq_1,Nat.sub_zero]
      using GuardSourceBinomial.exactCount 0 0 (d-1) m
  rw [←count,←card_range (2^a/3^(m+1)+1),←card_product]
  apply card_le_card_of_injOn (fun b => (z b%2^(d-1),b/3^(m+1)))
  · intro b B
    have v := (ForestMixedPrefix.prefix (x:=z b%2^(d-1)) (y:=z b) (r:=(d-1))
      (Nat.mod_mod ..) (d-1) le_rfl).1.trans (endStep b B).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos (d-1))),v⟩,
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (H b B).2.1))⟩
  intro b B c D e
  obtain ⟨r,q⟩ := Prod.mk.inj e
  have eq : Nat.ModEq 3 (z b) (z c) := (H b B).2.2.2.1.trans (H c D).2.2.2.1.symm
  rw [←Nat.mod_add_div (z b) (2^(d-1)),←Nat.mod_add_div (z c) (2^(d-1)),r] at eq
  have v := Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 3 2).pow_right (d-1))
    (Nat.ModEq.add_left_cancel' _ eq)
  have t : b%3^(m+1)=c%3^(m+1) := by
    apply Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 3 2).pow_left (m+1))
    rw [step b B,step c D,r,pow_succ]
    exact (v.mul_left' (3^m)).add_left _
  have s := Nat.mod_add_div b (3^(m+1))
  rw [t,q,Nat.mod_add_div] at s
  exact s.symm

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestSlotBound.bound, #[`ForestSlotEnd.strip,`GuardSourceBinomial.exactCount,`ForestMixedPrefix.prefix,`DeepFork.shadow,`Nat.ModEq.cancel_left_of_coprime,`Nat.ModEq.mul_left',`Finset.card_le_card_of_injOn])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestSlotBound
