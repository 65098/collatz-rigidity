import ForestTailBlock
import ForestTernaryCut
import ForestLotShare
namespace ForestLotDigits
open ForestLotShare IslandPortRatioLotDual IslandPortRatioLotShield StripPoolShieldHistory
open StripPoolPolicy StripPoolOnline StripPoolSample GuardDualTable GuardDualSlope
open ForestGateFamily Finset Classical Filter GateTest Clock24 CrossScale GuardLinkOrbitTail
open GuardLinkFlowReal ForestTernaryCut
noncomputable section
variable {n : ℕ} {S : Finset ℕ} {D : ℕ → Data n} {f : ℕ → Sample n}

def Digits (S : Finset ℕ) (D : ℕ → Data n) (k : ℕ) :=
  (∀ i∈S,∀ j b,∃ h d,h+d=clock (D i) j b ∧ bits n≤d ∧
    Tail n k (run (source (D i) j b) h) (GuardDualSlope.out (D i) j b) d) ∧
  ∀ (X Z T : ℕ → ℕ), (∀ i∈S,target D i (Z i)) →
    (∀ i∈S,Tail n k (X i) (Z i) (T i)) →
    let F := fun i => X i/2^(T i-bits n)
    (∀ i∈S,bits n≤T i ∧ F i<2^bits n) ∧ (S.image F).card=count n*num n

theorem digits (a : 2^128≤n) (h : Bundle f S D) :
    ∃ k≤height n,2^height n<3^k ∧ 3^k≤3*2^height n ∧ Digits S D k := by
  obtain ⟨k,b,p,q,r⟩ := ForestTernaryCut.cut a
  have A : bits n≤height n := by
    have := (StripPoolRates.room a).1
    unfold bits StripPreSpan.g;omega
  refine ⟨k,b,p,q,?_,?_⟩
  · intro i I j c
    obtain ⟨x,d,e,L⟩ := realTail a (h.2.1 i I).2.1 j c (show k≤2*height n by omega)
    exact ⟨x,d,e,(ForestTailBlock.read L p A).1,L⟩
  intro X Z T z L F
  refine ⟨fun i I => ⟨(ForestTailBlock.read (L i I) p A).1,
    (ForestTailBlock.read (L i I) p A).2.2⟩,?_⟩
  apply Eq.trans _ h.1
  apply card_image_of_injOn
  intro i I j J eq
  by_contra ne
  have sep : StripPoolAfter.Strong n (Z i) (Z j) := by
    obtain ⟨l,c,e⟩ := z i I
    obtain ⟨m,d,g⟩ := z j J
    rw [←e,←g]
    exact (h.2.2 i I j J ne l c m d).1
  apply GuardLinkOrbitCover.separate (L i I) (L j J) sep r
  rw [(ForestTailBlock.read (L i I) p A).2.1,(ForestTailBlock.read (L j J) p A).2.1]
  exact eq

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ ∃ f,History (count n) f ∧ Chose (rule n) f (count n) ∧
      ∃ S D,Bundle f S D ∧ IslandPortRatioLotSpread.Spread S D ∧ Diffuse S D ∧
        ∃ k≤height n,2^height n<3^k ∧ 3^k≤3*2^height n ∧ Digits S D k := by
  apply (ForestLotShare.forced bad).mono
  rintro n ⟨a,f,o,h,S,D,t,g,w⟩
  exact ⟨a,f,o,h,S,D,t,g,w,digits a t⟩
end

open Lean in
run_cmd do
  for (n, deps) in #[
      (`ForestLotDigits.digits, #[`ForestTailBlock.read, `ForestTernaryCut.cut, ``realTail,
        `GuardLinkOrbitCover.separate, `Finset.card_image_of_injOn]),
      (`ForestLotDigits.forced, #[`ForestLotDigits.digits, `ForestLotShare.forced])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestLotDigits
