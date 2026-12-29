import ForestPathImage

namespace ForestPathCount
open Finset Clock24 CrossScale ForestPathImage

theorem count {d m : ℕ} (D : 0<d) : (residues d m).card ≤ (d-1).choose m := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero D.ne'
  rw [Nat.succ_sub_one]
  have last (i) (I:i∈paths (s+1) m) : odds i s=m ∧ run i s%2=0 := by
    obtain ⟨_,E,G⟩ := mem_filter.mp I
    specialize G s (Nat.lt_succ_self s)
    rw [Nat.add_sub_cancel_left,pow_one] at G
    have q : m-odds i s<1 := by
      by_contra! t
      have := Nat.pow_le_pow_right (by decide : 0<3) t
      omega
    rw [odds] at E
    omega
  have c : ((range (2^s)).filter fun i => odds i s=m).card=s.choose m := by
    rw [card_filter]
    simpa only [GuardSourceBinomial.delta,pow_zero,one_mul,zero_add,odds.eq_1,Nat.sub_zero]
      using GuardSourceBinomial.exactCount 0 0 s m
  rw [←c]
  unfold residues
  apply card_image_le.trans
  apply card_le_card_of_injOn (fun i => i%2^s)
  · intro i I
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),
      (ForestMixedPrefix.prefix (x:=i%2^s) (y:=i) (r:=s) (Nat.mod_mod ..) s le_rfl).1.trans (last i I).1⟩
  intro i I j J E
  have e : i%2^(s+1)=j%2^(s+1) := by
    apply ForestMixedPrefix.converse
    intro t T
    by_cases a : t<s
    · exact (ForestMixedPrefix.prefix (x:=i) (y:=j) (r:=s) E t a.le).2 a
    rw [show t=s by omega,(last i I).2,(last j J).2]
  rwa [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp I).1),
    Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp J).1)] at e

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestPathCount.count, #[`GuardSourceBinomial.exactCount,`ForestMixedPrefix.prefix,`ForestMixedPrefix.converse])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestPathCount
