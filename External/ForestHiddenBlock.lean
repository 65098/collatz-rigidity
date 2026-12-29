import ForestHiddenBudget
import StripPoolBlind
import ForestCommonMany
namespace ForestHiddenBlock
open GuardLinkFan ForestGateFamily Finset Classical GateTest Filter
open StripPoolSample StripPoolPolicy StripPoolDense StripPoolBlind
open IslandPortRatioOrdered IslandPortRatioPalette ForestPoolPairs
noncomputable section
variable {n : ℕ}

theorem restrictHidden {f : ℕ → Sample n} {y : ℕ} {E W : Finset ℕ}
    (h : Hidden f y W) (s : E⊆W) : Hidden f y E := by
  obtain ⟨r,p,q⟩ := h
  exact ⟨r,fun i u => p i (s u),fun i u k v => q i (s u) k (s v)⟩

def Blocks (pol : Policy n) := ∃ f : ℕ → Sample n, Ordered (count n) (Done pol) f ∧
    ∀ m≤20, ∃ E⊆range (count n), E.card=m ∧ (∀ i∈E, real (F f i)) ∧
      (∀ i∈E,∀ j∈E,key (F f i)=key (F f j)) ∧
      ∃ Z : Finset ℕ, 2^((969-48*m)*height n/1000)<Z.card ∧ ∀ y∈Z,Hidden f y E

theorem block (a : 2^128≤n) {pol : Policy n} (p : Result pol) : Blocks pol := by
  obtain ⟨f,V,Y,o,s,_,k,q,t⟩ := p
  choose! T u d g using t
  refine ⟨f,o,?_⟩
  intro m b
  have h : V.card≤count n := (card_le_card s).trans (card_range _).le
  obtain ⟨l,r,w⟩ := ForestHiddenBudget.budget a b h q
  have z : 0<Y.card := lt_of_le_of_lt (Nat.zero_le _) w
  obtain ⟨E,e,c,Z,j,v,x⟩ := ForestCommonMany.many Y V T (deg n) (47*height n/1000+1) m
    z l (Nat.two_pow_pos _) r (fun y i => ⟨u y i,(d y i).le⟩)
  refine ⟨E,e.trans s,c,fun i b => peerReal (o.1 i (mem_range.mp (s (e b)))).1.1,
    fun i b j t => k i (e b) j (e t),Z,?_,fun y i => restrictHidden (g y (j i)) (x y i)⟩
  exact lt_of_not_ge fun H => w.not_ge (v.trans (Nat.mul_le_mul_right _ H))

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, Can (n:=n) (fun _ _ => True) ∧ ∀ pol : Policy n, Can pol → Blocks pol := by
  apply ((StripPoolBlind.forced bad).and_eventually (eventually_ge_atTop (2^128))).mono
  rintro n ⟨⟨c,p⟩,a⟩
  exact ⟨c,fun pol h => block a (p pol h)⟩
end

open Lean in
run_cmd do
  for (n, deps) in #[
      (`ForestHiddenBlock.restrictHidden, #[`StripPoolBlind.Hidden]),
      (`ForestHiddenBlock.block, #[`ForestHiddenBlock.restrictHidden, `ForestHiddenBudget.budget,
        `ForestCommonMany.many, `StripPoolPolicy.peerReal]),
      (`ForestHiddenBlock.forced, #[`ForestHiddenBlock.block, `StripPoolBlind.forced])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestHiddenBlock
