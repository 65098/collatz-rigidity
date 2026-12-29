import StripPrice
import PrefixGap

namespace LiftDiversity
open StripPrice StripExtensions IslandRestart IslandPortShear

theorem bound {D i g x : ℕ} (p : 0<g) (q : Start D i g x (x+1)) (l : x<2^i)
    (Y : Finset ℝ)
    (v : ∀ t∈passes D i g x (x+1), ∀ j, First D (x+2^i*t+1) j →
      skew (x+2^i*t) D i j ∈ Y) :
    (1-4/Real.exp (g/2048:ℝ))*2^(7*g-5) ≤ (Y.card:ℝ) := by
  classical
  let P := passes D i g x (x+1)
  let f := fun t : ℕ => x+2^i*t
  let S := P.image f
  have c : S.card=P.card := by
    apply Finset.card_image_iff.mpr
    intro u _ w _ e
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos i) (Nat.add_left_cancel e)
  have s : S ⊆ Finset.range (2^(i+16*g)) := by
    intro y h
    obtain ⟨t,m,rfl⟩ := Finset.mem_image.mp h
    have a := Finset.mem_range.mp (Finset.mem_filter.mp m).1
    have b := Nat.mul_le_mul_left (2^i) (Nat.succ_le_of_lt a)
    rw [Nat.mul_succ] at b
    apply Finset.mem_range.mpr
    unfold f
    rw [pow_add]
    omega
  have r (y) (h : y∈S) : y%2^i=x := by
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp h
    exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt l)
  have j (y) : ∃ n, y∈S → First D y i ∧ First D (y+1) n ∧
      max i n ≤ i+16*g ∧ 7*g-5 ≤ max i n-min i n := by
    by_cases h : y∈S
    · obtain ⟨t,m,rfl⟩ := Finset.mem_image.mp h
      have z : Full D i g (f t) (f t+1) := by
        unfold f
        rw [add_right_comm x]
        exact (Finset.mem_filter.mp m).2
      obtain ⟨a,_,d,b,u,o,_,e,_⟩ := z
      exact ⟨i+d,fun _ => ⟨a.1,e.firstR,by omega,by omega⟩⟩
    exact ⟨0, fun a => (h a).elim⟩
  choose J hJ using j
  have lower (y) (h : y∈S) : i ≤ min i (J y) := by
    obtain ⟨t,m,rfl⟩ := Finset.mem_image.mp h
    have a := (Finset.mem_filter.mp m).2.1.2.1
    rw [add_right_comm x 1] at a
    exact le_min le_rfl (le_of_not_gt fun e => a _ e.le (hJ _ h).2.1.1)
  have z := PrefixGap.localBound (I:=fun _ => i) (J:=J) s hJ lower x r Y (by
    intro y h
    obtain ⟨t,m,rfl⟩ := Finset.mem_image.mp h
    exact v t m _ (hJ _ h).2.1)
  rw [c,pow_add 2 i,pow_add 2 i,mul_left_comm,mul_left_comm Y.card] at z
  have e : (P.card:ℝ)*2^(7*g-5) ≤ (Y.card:ℝ)*2^(16*g) := by
    exact_mod_cast Nat.le_of_mul_le_mul_left z (Nat.two_pow_pos i)
  apply (mul_le_mul_of_nonneg_right (dense p q) (by positivity : (0:ℝ)≤2^(7*g-5))).trans
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact e

open Lean in
run_cmd do
  let n := `LiftDiversity.bound
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in [`PrefixGap.localBound, `StripPrice.dense] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"

end LiftDiversity
