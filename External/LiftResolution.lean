import LiftDiversity
import IslandPortResolution
import ExplicitStart

namespace LiftResolution
open StripPrice StripExtensions IslandRestart IslandPortShear

theorem bound {g L : ℕ} (p : 0<g) (b : L≤7*g-5) (Y : Finset ℝ)
    (v : ∀ t∈passes (2*g) (2*g) g 0 1, 0<t → ∀ j,
      First (2*g) (2^(2*g)*t+1) j →
      ∃ z∈Y, skew (2^(2*g)*t) (2*g) (2*g) j ∈ Set.Ico z (z+1/2^L)) :
    (1-4/Real.exp (g/2048:ℝ)-1/2^(16*g))*2^L ≤ (Y.card:ℝ)*(18*g+1) := by
  classical
  let P := passes (2*g) (2*g) g 0 1
  let T := P.erase 0
  let f := fun t : ℕ => 2^(2*g)*t
  let S := T.image f
  have c : S.card=T.card := by
    apply Finset.card_image_iff.mpr
    intro u _ w _ e
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) e
  have s : S ⊆ Finset.range (2^(2*g+16*g)) := by
    intro y h
    obtain ⟨t,m,rfl⟩ := Finset.mem_image.mp h
    have a := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_erase.mp m).2).1
    rw [Finset.mem_range,pow_add]
    exact Nat.mul_lt_mul_of_pos_left a (Nat.two_pow_pos _)
  have r (y) (h : y∈S) : y%2^(2*g)=0 := by
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp h
    exact Nat.mul_mod_right _ _
  have w (y : ℕ) : ∃ n : ℕ, ∃ z : ℝ, y∈S →
      (First (2*g) y (2*g) ∧ First (2*g) (y+1) n ∧
      max (2*g) n ≤ 2*g+16*g ∧ L ≤ max (2*g) n-min (2*g) n ∧ 2*g ≤ min (2*g) n) ∧
      z∈Y ∧ skew y (2*g) (2*g) n ∈ Set.Ico z (z+1/2^L) := by
    by_cases h : y∈S
    · obtain ⟨t,m,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨nz,mem⟩ := Finset.mem_erase.mp m
      have z : Full (2*g) (2*g) g (f t) (f t+1) := by
        simpa only [f, zero_add, add_comm 1] using (Finset.mem_filter.mp mem).2
      obtain ⟨a,_,d,B,u,o,_,e,_⟩ := z
      obtain ⟨Z,q,k⟩ := v t mem (Nat.pos_of_ne_zero nz) _ e.firstR
      exact ⟨_,Z,fun _ => ⟨⟨a.1,e.firstR,by omega,by omega,by omega⟩,q,k⟩⟩
    exact ⟨0,0,fun a => (h a).elim⟩
  choose J Z hJ using w
  have z := IslandPortResolution.cover (I:=fun _ => 2*g) (J:=J) s
    (fun y h => (hJ y h).1) 0 r Y Z (fun y h => (hJ y h).2.1) (by
      intro x a y d e _
      obtain ⟨l,u⟩ := (hJ x a).2.2
      obtain ⟨m,n⟩ := (hJ y d).2.2
      rw [e] at l u
      rw [abs_lt]
      constructor <;> linarith)
  rw [c,pow_add 2 (2*g) L,pow_add 2 (2*g) (16*g),mul_left_comm,
    mul_left_comm (Y.card * _)] at z
  have t := Nat.le_of_mul_le_mul_left z (Nat.two_pow_pos _)
  rw [show 2*g+16*g=18*g by omega] at t
  have e : (T.card:ℝ)*2^L ≤ (Y.card:ℝ)*(18*g+1)*2^(16*g) := by exact_mod_cast t
  have d : (P.card:ℝ) ≤ T.card+1 := by
    exact_mod_cast (show P.card ≤ T.card+1 by
      unfold T
      rw [Finset.card_erase_eq_ite]
      split <;> omega)
  have a : 1-4/Real.exp (g/2048:ℝ)-1/2^(16*g) ≤ (T.card:ℝ)/2^(16*g) := by
    rw [sub_le_iff_le_add, ← add_div]
    exact (ExplicitStart.dense g p).trans (div_le_div_of_nonneg_right d (by positivity))
  apply (mul_le_mul_of_nonneg_right a (by positivity : (0:ℝ)≤2^L)).trans
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact e

open Lean in
run_cmd do
  let n := `LiftResolution.bound
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in [`IslandPortResolution.cover, `ExplicitStart.dense, `Finset.card_erase_eq_ite] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end LiftResolution
