import ForestTriTwinHit

namespace ForestReuseCap
open Finset ForestTriTwinHit

theorem cap {a j v:ℕ} {A:Finset ℕ} {f:ℕ→ℕ} (I:Set.InjOn f A) (H:∀ q∈A,f q<2^a)
    (P:∀ q∈A,alt f q j v) : A.card ≤ 2*((2^a-1)/3^(j+1)+1) := by
  let r := fun q => f q%3^(j+1)
  let d := fun q => r q/3^j
  have digit (q) : d q<3 := by
    unfold d
    rw [Nat.div_lt_iff_lt_mul (by positivity),mul_comm,←pow_succ]
    exact Nat.mod_lt _ (by positivity)
  have eq (q) (Q:q∈A) : r q=f v%3^j+3^j*d q := by
    have e := Nat.mod_add_div (r q) (3^j)
    have l : r q%3^j=f v%3^j :=
      (Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 (Nat.le_succ j))).trans (P q Q).1.symm
    rw [l] at e
    exact e.symm
  have c : ((range 3).erase (d v)).card=2 := by
    rw [card_erase_of_mem (mem_range.mpr (digit v)),card_range]
  conv_rhs => lhs; rw [←c]
  rw [←card_range ((2^a-1)/3^(j+1)+1),←card_product]
  apply card_le_card_of_injOn (fun q => (d q,f q/3^(j+1)))
  · intro q Q
    refine mem_product.mpr ⟨mem_erase.mpr ⟨?_,mem_range.mpr (digit q)⟩,
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (show f q≤2^a-1 by have := H q Q;omega)))⟩
    intro e
    change d q=d v at e
    have b := Nat.mod_add_div (r v) (3^j)
    rw [show r v%3^j=f v%3^j from Nat.mod_mod_of_dvd _ (pow_dvd_pow 3 (Nat.le_succ j))] at b
    apply (P q Q).2
    change r v=r q
    rw [eq q Q,e]
    exact b.symm
  intro x X y Y E
  obtain ⟨s,t⟩ := Prod.mk.inj E
  have R : f x%3^(j+1)=f y%3^(j+1) := by
    change r x=r y
    rw [eq x X,eq y Y,s]
  apply I X Y
  have b := Nat.mod_add_div (f x) (3^(j+1))
  rw [R,t,Nat.mod_add_div] at b
  exact b.symm

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestReuseCap.cap, #[`Nat.mod_add_div,`Finset.card_le_card_of_injOn,`Finset.card_erase_of_mem])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestReuseCap
