import PrefixGap
import SkewDiversity
import PrefixMass

namespace LocalDiversity
open GateTest Filter IslandRestart IslandPortShear SafeSources Classical PrefixMass
noncomputable section

def node (h x m : ℕ) := (pool h).filter fun y => y%2^m=x%2^m

def Covers (h x m : ℕ) (Y : Finset ℝ) :=
  ∀ y ∈ node h x m, ∀ i j, First (h/8) y i → First (h/8) (y+1) j →
    skew y (h/8) i j ∈ Y

theorem localBound {h x m : ℕ} (l : 2^128≤h) (b : m ≤ h/8) {Y : Finset ℝ}
    (v : Covers h x m Y) :
    (node h x m).card * 2^(m+StripSigned.K (h/8)+1) ≤ Y.card * 2^(h+1) := by
  have w (x : ℕ) : ∃ i j : ℕ, x∈pool h →
      First (h/8) x i ∧ First (h/8) (x+1) j ∧ max i j ≤ h+1 ∧
        StripSigned.K (h/8)+1 ≤ max i j-min i j := by
    by_cases t : x∈pool h
    · obtain ⟨m,p⟩ := Finset.mem_filter.mp t
      have e : ¬StripLockGap.exception (ActiveWalk.window 5 1) h x :=
        fun a => a.elim p.1 p.2
      obtain ⟨i,j,a,b,c,_,f⟩ := StripLockGap.bound l (Finset.mem_filter.mp m).2 e
      exact ⟨i,j,fun _ => ⟨a,b,by omega,f⟩⟩
    exact ⟨0,0,fun a => (t a).elim⟩
  choose I J f using w
  have s : pool h ⊆ Finset.range (2^(h+1)) := by
    rw [pow_succ']
    intro x t
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp t).1).1
  have sub : node h x m ⊆ pool h := Finset.filter_subset _ _
  rw [add_assoc m]
  apply PrefixGap.localBound (sub.trans s) (fun y u => f y (sub u)) _ (x%2^m)
    (fun _ u => (Finset.mem_filter.mp u).2) Y
  · intro y u
    exact v y u _ _ (f y (sub u)).1 (f y (sub u)).2.1
  intro y u
  obtain ⟨o,p,_⟩ := f y (sub u)
  exact le_min (b.trans (StripSigned.floor o)) (b.trans (StripSigned.floor p))

def Diverse (h x : ℕ) := ∀ m ≤ h/8, ∀ Y, Covers h x m Y →
  2^(StripSigned.K (h/8)) < 2*(h+1)^2*Y.card

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ᶠ h : ℕ in atTop, 2^h < (h+1)^2*(pool h).card ∧
      (pool h).card ≤ 2*((pool h).filter (Diverse h)).card := by
  apply ((SafeSources.often bad).and_eventually (eventually_ge_atTop (2^128))).mono
  rintro h ⟨d,l⟩
  refine ⟨d,(unrestricted (pool h) h).trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))⟩
  intro x u
  obtain ⟨p,r⟩ := Finset.mem_filter.mp u
  refine Finset.mem_filter.mpr ⟨p,?_⟩
  intro m b Y v
  have f : (pool h).card ≤ 2*2^m*(node h x m).card := r m (by omega)
  have e := localBound l b v
  apply Nat.lt_of_mul_lt_mul_right (a:=2^(h+1))
  calc
    _ = 2^h * 2^(StripSigned.K (h/8)+1) := by rw [pow_succ,pow_succ]; ring
    _ < (h+1)^2*(2*2^m*(node h x m).card)*2^(StripSigned.K (h/8)+1) :=
      Nat.mul_lt_mul_of_pos_right (d.trans_le (Nat.mul_le_mul_left _ f)) (by positivity)
    _ = 2*(h+1)^2*((node h x m).card*2^(m+StripSigned.K (h/8)+1)) := by
      rw [add_assoc m,pow_add 2 m]; ring
    _ ≤ _ := by rw [mul_assoc (2*(h+1)^2)]; exact Nat.mul_le_mul_left _ e

end
open Lean in
run_cmd do
  for (n,deps) in #[
      (`LocalDiversity.localBound, #[`PrefixGap.localBound, `StripLockGap.bound, `StripSigned.floor]),
      (`LocalDiversity.forced, #[`SafeSources.often, `PrefixMass.unrestricted, `LocalDiversity.localBound])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end LocalDiversity
