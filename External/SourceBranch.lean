import PrefixTree
import SourceDensity

namespace SourceBranch
open Classical GateTest Clock24 CrossScale StripClockCost Filter SourceDensity

def arm (r i t j : ℕ) :=
  run r j + 3^(odds r j)*(2^(i-j)*t)

theorem shadow {j i : ℕ} (l : j≤ i) (r t : ℕ) :
    odds (r+2^i*t) j = odds r j ∧ run (r+2^i*t) j = arm r i t j := by
  have a := DeepFork.shadow r (2^(i-j)*t) j
  rw [← mul_assoc,← pow_add,Nat.add_sub_of_le l] at a
  exact a

def Witness (h r i t : ℕ) :=
  keep h (r+2^i*t) ∧ ∀ j≤ i,
    odds (r+2^i*t) j = odds r j ∧ odds (r+2^i*t+1) j = odds (r+1) j ∧
    run (r+2^i*t) j = arm r i t j ∧ run (r+2^i*t+1) j = arm (r+1) i t j ∧
    Converges (arm r i t j) ∧ ¬Converges (arm (r+1) i t j)

theorem witnessed {h r i t : ℕ} (p : keep h (r+2^i*t)) : Witness h r i t := by
  refine ⟨p,fun j l => ?_⟩
  obtain ⟨a,b⟩ := shadow l r t
  have w := shadow l (r+1) t
  rw [add_right_comm r 1] at w
  refine ⟨a,w.1,b,w.2,?_,?_⟩
  · rw [← b]
    exact (WordCover.reach _ _).mp p.1.1.2.1
  rw [← w.2]
  exact fun c => p.1.1.2.2 ((WordCover.reach _ _).mpr c)

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ᶠ h : ℕ in atTop, ∃ x ∈ pool h, ∀ i≤h, ∃ T : Finset ℕ,
      x/2^i∈T ∧ 2^(h-i)<(h+1)^2*T.card ∧
      ∀ t∈T, 2^(h-i)≤t ∧ t<2*2^(h-i) ∧ Witness h (x%2^i) i t := by
  apply (SourceDensity.often bad).mono
  intro h d
  have p : (pool h).Nonempty := by
    by_contra! a
    simp [a] at d
  obtain ⟨x,u,g⟩ := PrefixTree.branch (pool h) h p
  refine ⟨x,u,fun i l => ?_⟩
  let A := (pool h).filter fun y => y%2^i=x%2^i
  let f := fun y : ℕ => y/2^i
  have eq (y : ℕ) (a : y∈A) : x%2^i+2^i*f y=y := by
    rw [← (Finset.mem_filter.mp a).2]
    exact Nat.mod_add_div _ _
  have c : (A.image f).card=A.card := by
    apply Finset.card_image_iff.mpr
    intro y a z b v
    exact (eq y a).symm.trans (by rw [v];exact eq z b)
  refine ⟨A.image f,Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨u,rfl⟩,rfl⟩,?_,?_⟩
  · rw [c]
    have m : (pool h).card≤2^i*A.card := g i l
    apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
    rw [← pow_add,Nat.add_sub_of_le l,mul_left_comm]
    exact d.trans_le (Nat.mul_le_mul_left _ m)
  intro t a
  obtain ⟨y,b,rfl⟩ := Finset.mem_image.mp a
  obtain ⟨v,q⟩ := Finset.mem_filter.mp (show y∈pool h from (Finset.mem_filter.mp b).1)
  have z := Finset.mem_range.mp v
  have r := Nat.two_pow_pos i
  refine ⟨(Nat.le_div_iff_mul_le r).mpr ?_,(Nat.div_lt_iff_lt_mul r).mpr ?_,witnessed ?_⟩
  · rw [← pow_add,Nat.sub_add_cancel l]
    exact q.1.1.1
  · rw [mul_assoc,← pow_add,Nat.sub_add_cancel l]
    exact z
  rw [eq y b]
  exact q

open Lean in
run_cmd do
  for (n,deps) in #[
      (`SourceBranch.shadow, #[`DeepFork.shadow]),
      (`SourceBranch.witnessed, #[`SourceBranch.shadow, `WordCover.reach]),
      (`SourceBranch.forced, #[`SourceDensity.often, `PrefixTree.branch, `SourceBranch.witnessed,
        `Finset.card_image_iff])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end SourceBranch
