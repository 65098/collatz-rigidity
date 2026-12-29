import DepthPacking
import DepthScale
import FinalGoal

namespace DepthEntropy
open DepthPacking IslandPortMulti DepthScale Filter GateTest Classical
noncomputable section

def Costly (L n M : ℕ) (D : ℕ → ℕ) (T : Finset ℕ) (I J : ℕ → ℕ → ℕ) :=
  ∀ (Y : Finset (ℕ → ℝ)), (∀ x∈T, ∃ z∈Y, ∀ d<n,
    val D I J x d ∈ Set.Ico (z d) (z d+1/2^L)) → M < Y.card

set_option exponentiation.threshold 1200 in
theorem lower {h L n : ℕ} {D : ℕ → ℕ} {T : Finset ℕ} {I J : ℕ → ℕ → ℕ}
    (l : 2^1024≤h) (e : L = width h) (g : Frame h L n D T I J) :
    Costly L n (2^(h/1024)) D T I J := by
  intro Y v
  obtain ⟨s,m,u,_,_,p,o,c⟩ := g
  have ne : T.Nonempty := by
    by_contra! a
    simp [a] at m
  obtain ⟨x,a,b⟩ := Finset.exists_min_image T (fun x => (good I J L x n).card) ne
  let B := (good I J L x n).card
  have low : h/256 ≤ B*L := by
    have w : h ≤ 128*(B*L) := by rw [mul_comm B]; simpa only [mul_assoc] using c x a
    omega
  have ss : T ⊆ Finset.range (2^(h+1)) := by
    rw [pow_succ']
    intro y q
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (s q)).1).1).1
  have F (y : ℕ) : ∃ z : ℕ → ℝ, y∈T → z∈Y ∧ ∀ d<n,
      val D I J y d ∈ Set.Ico (z d) (z d+1/2^L) := by
    by_cases q : y∈T
    · obtain ⟨z,r⟩ := v y q
      exact ⟨z,fun _ => r⟩
    exact ⟨0,fun t => (q t).elim⟩
  choose f hf using F
  have r : T.card*2^(0+B*L) ≤ Y.card*(h+1+1)^n*2^(h+1) := by
    apply multi (D:=D) (I:=I) (J:=J) ss _ o b 0 (by intro y _; rw [pow_zero,Nat.mod_one]) (by omega) Y f
      (fun y q => (hf y q).1)
    · intro y q z t eq d w _ _
      have l1 := (hf y q).2 d w
      have l2 := (hf z t).2 d w
      rw [eq] at l1
      rw [Set.mem_Ico] at l1 l2
      rw [abs_lt]; constructor <;> linarith
    intro y q d w
    obtain ⟨A,B,C,E⟩ := p y q d w
    exact ⟨A,B,by omega,by omega⟩
  rw [zero_add] at r
  apply DepthScale.absorb l (e ▸ u)
  apply Nat.lt_of_mul_lt_mul_right (a:=2^h)
  calc
    _ ≤ 2^(B*L)*2^h := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) low)
    _ < 2^(B*L)*(128*(h+1)^2*T.card) := Nat.mul_lt_mul_of_pos_left m (Nat.two_pow_pos _)
    _ = 128*(h+1)^2*(T.card*2^(B*L)) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ r).trans (by rw [pow_succ 2 h]; ring_nf; exact le_rfl)

set_option exponentiation.threshold 1200 in
theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ᶠ h : ℕ in atTop, ∃ n D T I J, Frame h (width h) n D T I J ∧
      Costly (width h) n (2^(h/1024)) D T I J := by
  apply ((DepthPool.often bad).and_eventually (eventually_ge_atTop (2^1024))).mono
  rintro h ⟨m,l⟩
  obtain ⟨p,b,w⟩ := DepthScale.scale l
  obtain ⟨n,D,T,I,J,g⟩ := DepthPacking.build (by omega) p b w m
  exact ⟨n,D,T,I,J,g,lower l rfl g⟩

end

open Lean in
run_cmd do
  for (n,deps) in #[
      (`DepthEntropy.lower, #[`IslandPortMulti.multi, `DepthScale.absorb, `Finset.exists_min_image]),
      (`DepthEntropy.forced, #[`DepthPool.often, `DepthScale.scale, `DepthPacking.build, `DepthEntropy.lower])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end DepthEntropy
