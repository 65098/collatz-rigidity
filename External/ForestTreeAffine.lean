import ForestTreeWeight

namespace ForestTreeAffine
open ForestTreeWeight Finset

theorem affine {j q : ℕ} {W:Finset ℕ} {f:ℕ→ℤ} (Q:q∈W) (H:full W j q)
    (I:∀ x∈W,∀ y∈W,∀ i≤j+1,(f x%(16:ℤ)^i=f y%(16:ℤ)^i ↔ x%16^i=y%16^i)) :
    ∀ d:ℕ,d<16 → ∃ w∈W,f w%(16:ℤ)^(j+1)=f q%(16:ℤ)^j+(16:ℤ)^j*d := by
  choose w Wm E using (fun i : Fin 16 => H i.val i.isLt)
  let M := (16:ℤ)^j
  have p : 0<M := by unfold M; positivity
  let v := fun i => f (w i)%(16:ℤ)^(j+1)
  have rem (i : Fin 16) : v i%M=f q%M := by
    unfold v M
    rw [Int.emod_emod_of_dvd _ (pow_dvd_pow (16:ℤ) (Nat.le_succ j))]
    apply (I _ (Wm i) q Q j (Nat.le_succ j)).mpr
    rw [←Nat.mod_mod_of_dvd (w i) (pow_dvd_pow 16 (Nat.le_succ j)),E,
      Nat.add_mul_mod_self_left,Nat.mod_mod]
  have digit (i : Fin 16) : ∃ d : Fin 16, v i=f q%M+M*(d.val:ℤ) := by
    have a : 0≤v i := Int.emod_nonneg _ (by positivity)
    have b : v i<16*M := by
      unfold v M
      rw [←pow_succ']
      exact Int.emod_lt_of_pos _ (by positivity)
    have c := Int.ediv_nonneg a p.le
    have e := (Int.ediv_lt_iff_lt_mul p).mpr b
    refine ⟨⟨(v i/M).toNat,by omega⟩,?_⟩
    simp only [Int.toNat_of_nonneg c,←rem i]
    exact (Int.emod_add_mul_ediv _ _).symm
  choose g G using digit
  have inj : Function.Injective g := by
    intro i k e
    have A : v i=v k := by rw [G i,G k,e]
    have B := (I _ (Wm i) _ (Wm k) _ le_rfl).mp A
    rw [E,E] at B
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel B))
  intro d D
  obtain ⟨i,e⟩ := (Finite.surjective_of_injective inj) (⟨d,D⟩ : Fin 16)
  exact ⟨w i,Wm i,by simpa only [e] using G i⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestTreeAffine.affine, #[`Finite.surjective_of_injective,`Int.emod_add_mul_ediv])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestTreeAffine
