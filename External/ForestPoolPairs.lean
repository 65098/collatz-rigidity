import ForestPoolFamily
import StripPoolFork
namespace ForestPoolPairs
open GuardDualTable GuardLinkFan GuardDualSlope StripPoolFork ForestGateFamily
open StripNearTest StripPreSpan StripFuzzySpan Finset Classical Filter GateTest
noncomputable section
variable {n : ℕ}
structure Pair (n : ℕ) where
  U : Finset ℕ
  F : Data n
  j : Fin (n+1)
  r : Fin (n+1)
  k : Fin (n+1)
  L : Finset ℕ
  R : Finset ℕ
  z : ℕ
  D : ℕ → Port n
  v : ℕ

def real (P : Pair n) := Fan P.U P.F P.j P.r P.k P.L P.R P.z P.D ∧
  P.U.card≤StripPoolCharge.room n ∧ P.v∈P.R
def row (P : Pair n) := (P.D P.v).D (P.D P.v).i
def val (P : Pair n) (b : Bool) := out (row P) (P.D P.v).c b
def both (P : Pair n) := (univ : Finset Bool).image (val P)
theorem ends (P : Pair n) (h : real P) (a : 2^128≤n) :
    Converges (val P false) ∧ ¬Converges (val P true) ∧ val P true=P.v ∧
    ∀ x∈both P, x∈shell n ∧ ∀ y∈P.U, y∈shell n → ¬Around y x (tol n) := by
  have g := h.1.2.2.2.2.2.2.1 P.v h.2.2
  have f := h.1.2.2.2.2.2.2.2.1 P.v h.2.2
  have d := (g.2.2.1.1.2 (P.D P.v).c).2.2.2.2.2.2
  refine ⟨d.1,d.2,g.2.2.2.2.1,?_⟩
  intro x t
  obtain ⟨b,_,rfl⟩ := mem_image.mp t
  exact ForestPoolAvoid.far a f h.2.1 g.2.1 _ b

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∃ f : ℕ → Pair n,
      (∀ i<StripPoolCharge.room n/2, real (f i) ∧ Converges (val (f i) false) ∧ ¬Converges (val (f i) true)) ∧
      ∀ i<StripPoolCharge.room n/2,∀ j<StripPoolCharge.room n/2,i≠j →
        ∀ b c, ¬Around (val (f i) b) (val (f j) c) (tol n) := by
  apply (StripPoolFork.forced bad).mono
  rintro n ⟨a,h⟩
  have pick (U : Finset ℕ) (b : U.card≤StripPoolCharge.room n) :
      ∃ P : Pair n, real P ∧ (both P).card≤2 ∧ ∀ y∈U,∀ z∈both P,
        y∈shell n → z∈shell n → ¬Around y z (tol n) := by
    obtain ⟨F,j,r,k,L,R,z,D,g⟩ := h U
    have u : F.v k∈R := g.2.2.2.2.1.2.1
    let P : Pair n := ⟨U,F,j,r,k,L,R,z,D,F.v k⟩
    have s : real P := ⟨g,b,u⟩
    exact ⟨P,s,card_image_le.trans (by simp),fun y v x t e _ => (ends P s a).2.2.2 x t |>.2 y v e⟩
  obtain ⟨f,p,q⟩ := ForestPoolPack.pack both real
    (fun y z => y∈shell n → z∈shell n → ¬Around y z (tol n))
    (fun _ _ f y z e => f z y e.symm) _ _ _ (Nat.div_mul_le_self _ 2) pick
  refine ⟨f,fun i u => ⟨p i u,(ends _ (p i u) a).1,(ends _ (p i u) a).2.1⟩,?_⟩
  intro i u j v e b c
  have m (i) (b) : val (f i) b∈both (f i) := mem_image_of_mem _ (mem_univ _)
  exact q i u j v e _ (m i b) _ (m j c) ((ends _ (p i u) a).2.2.2 _ (m i b)).1
    ((ends _ (p j v) a).2.2.2 _ (m j c)).1
end
open Lean in
run_cmd do
  for (n, deps) in #[
      (`ForestPoolPairs.ends, #[`ForestPoolAvoid.far]),
      (`ForestPoolPairs.forced, #[`ForestPoolPairs.ends, `ForestPoolPack.pack,
        `StripPoolFork.forced, `Nat.div_mul_le_self])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestPoolPairs
