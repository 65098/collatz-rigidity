import ForestRatioActive
import ForestRatioFloor
import ForestRatioScale
namespace ForestRatioLimit
open ForestGateFamily ForestPoolPairs GuardLinkJumpBox ForestRatioActive ForestRatioFloor
open StripTriStamp Finset Classical
noncomputable section
variable {n H v K : ℕ} {P : Pair n} {i : Arm n}
theorem reduce (h : Cost P i H v K) (p : 0<v) :
    ∃ L : List ℕ, L.Nodup ∧ (∀ x∈L,v<x ∧ ∃ j,modulus P i j=x) ∧
      bill (radix n) H v L ≤ K := by
  induction h with
  | last => exact ⟨[],List.nodup_nil,by simp,le_rfl⟩
  | @more v K j h _ ih =>
    have pos : 0<modulus P i j := by unfold modulus; have := GuardLinkQuietDen.positive P i j;omega
    obtain ⟨L,l,s,b⟩ := ih pos
    rcases (Nat.le_of_dvd pos h).eq_or_lt with e|e
    · subst v
      exact ⟨L,l,s,b.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))⟩
    refine ⟨modulus P i j::L,List.nodup_cons.mpr ⟨fun t => (lt_irrefl _ (s _ t).1),l⟩,?_,
      Nat.mul_le_mul_left _ b⟩
    intro x X
    rcases List.mem_cons.mp X with rfl|u
    · exact ⟨e,j,rfl⟩
    exact ⟨e.trans (s _ u).1,(s _ u).2⟩

theorem limit (a : 2^128≤n) (h : Cost P i H 1 K) :
    H < K*2^(height n/1000) := by
  obtain ⟨L,l,s,b⟩ := reduce h (by decide)
  have sub : L.toFinset⊆univ.image (modulus P i) := by
    intro x X
    obtain ⟨j,u⟩ := (s _ (List.mem_toFinset.mp X)).2
    exact mem_image.mpr ⟨j,mem_univ _,u⟩
  have size := (card_le_card sub).trans card_image_le
  rw [List.toFinset_card_of_nodup l,card_univ] at size
  have t : L.length≤2*(n+1) := by
    simpa [GuardLinkJumpBox.Arm,IslandPortRatioRelay.Col,mul_comm] using size
  have e := ForestRatioFloor.floor (radix n) 1 H (Nat.two_pow_pos _) (by decide) L
    (fun x X => Nat.zero_lt_one.trans (s x X).1)
  rw [mul_one] at e
  exact e.trans_le (Nat.mul_le_mul b (ForestRatioScale.scale a (Nat.succ_le_succ t)))

theorem gap (a : 2^128≤n) {k : ℕ} (h : Cost P i (2^(height n-k)) 1 K) :
    2^(height n-k-height n/1000) ≤ K := by
  have q := limit a h
  by_cases t : height n/1000≤height n-k
  · rw [←Nat.sub_add_cancel t,pow_add] at q
    exact (Nat.lt_of_mul_lt_mul_right q).le
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge t),pow_zero]
  exact Nat.pos_of_ne_zero (by intro e;rw [e,zero_mul] at q;exact (Nat.not_lt_zero _ q))
end

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestRatioLimit.reduce, #[`GuardLinkQuietDen.positive,`Nat.le_of_dvd]),
      (`ForestRatioLimit.limit, #[`ForestRatioLimit.reduce,`ForestRatioFloor.floor,`ForestRatioScale.scale]),
      (`ForestRatioLimit.gap, #[`ForestRatioLimit.limit,`Nat.lt_of_mul_lt_mul_right])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext,`Classical.choice,`Quot.sound].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestRatioLimit
