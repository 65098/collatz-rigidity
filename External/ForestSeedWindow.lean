-- Adapted from IslandPortRatioFineWindow to preserve the seeded upper endpoint exclusion.
import ForestSeedOnline
import ForestSeedAway
import IslandPortRatioFineWindow
namespace ForestSeedWindow
open IslandPortRatioFineWindow
open StripPoolWindow
open GuardDualTable GuardLinkFan GuardDualSlope ForestGateFamily Finset Classical GateTest Filter
open StripPoolFork StripPoolSample StripPoolAfter StripPoolPolicy StripPoolOnline
open IslandPortRatioPoolWord IslandPortRatioPoolMatch ForestPoolPairs IslandPortRatioPalette
open IslandPortRatioOrdered StripPoolDense StripPoolFrequent StripPoolBlind
noncomputable section
variable {n : ℕ}
def Output (r : Rule n) :=
  ∃ (f : ℕ → Sample n) (V : Finset ℕ), Ordered (count n) (fun _ => True) f ∧
    Chose r f (count n) ∧ (∀ i<count n,∀ z∈lot (f i),z+(StripPreSpan.tol n-1)<2^height n) ∧ V⊆range (count n) ∧ 2^(46*height n/1000)<V.card ∧
    (∀ i∈V,∀ k∈V,key (F f i)=key (F f k)) ∧ ∃ i∈V,∀ m≤32, IslandPortRatioFineWindow.Block f V i m

theorem result (h : Ready n) {r : Rule n} (p : allowed r) : Output r := by
  have b0 : ({2^height n} : Finset ℕ).card ≤ StripPoolCharge.room n/4 := by
    rw [card_singleton,Nat.le_div_iff_mul_le (by decide : 0<4)]
    have := (StripPoolRates.room h.1).1
    unfold StripPoolCharge.room
    exact Nat.pow_le_pow_right (by decide : 0<2) (show 2≤_ by omega)
  obtain ⟨f,o,u,T⟩ := ForestSeedOnline.build h p _ b0 le_rfl
  have away (i) (I : i<count n) := ForestSeedAway.away h.1 (o.1 i I).1
    ((T i I).2 (mem_singleton_self _))
  have d (i) (u : i<count n) : real (F f i) := peerReal (o.1 i u).1.1
  obtain ⟨V,s,b,c⟩ := StripPoolDense.extract h.1 d
  obtain ⟨D,t,l,g,w,q,j⟩ := IslandPortRatioFine.rates h.1 b
  have e (i) (v : i∈V) := supply h.1 (d i (mem_range.mp (s v)))
  obtain ⟨i,v,k⟩ := StripPoolRepeat.block V (range (2^bits n)) (fun i => words (F f i))
    (IslandPortRatioFine.size n) D (later n) t (fun i u => ⟨(e i u).1,l.trans (e i u).2⟩)
    (by rw [card_range];exact g) w ((Nat.two_pow_pos _).trans b)
    (Nat.two_pow_pos _) (by omega)
  refine ⟨f,V,o,u,away,s,b,c,i,v,?_⟩
  intro m m0
  obtain ⟨E,a,e0,b0,Y,l0,k0⟩ := k m (by omega)
  rw [j] at l0
  exact ⟨E,a,e0,b0,Y,IslandPortRatioFine.gain h.1 m0 l0,
    fun y t => ⟨k0 y t,retain h.1 o s c a ⟨i,b0⟩ (k0 y t)⟩⟩


end

open Lean in
run_cmd do
  let n := `ForestSeedWindow.result
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Classical.choice,`Quot.sound].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestSeedOnline.build,`ForestSeedAway.away,`StripPoolDense.extract,`IslandPortRatioFine.rates,`StripPoolRepeat.block,`StripPoolWindow.retain] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestSeedWindow
