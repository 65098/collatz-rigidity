import StripPoolWindow
namespace RightOnline
open GuardDualTable GuardLinkFan GuardDualSlope ForestGateFamily Finset Classical GateTest Filter
open StripPoolFork StripPoolSample StripPoolAfter StripPoolPolicy StripPoolOnline
open IslandPortRatioPoolWord IslandPortRatioPoolMatch ForestPoolPairs IslandPortRatioPalette
open IslandPortRatioOrdered StripPoolDense StripPoolFrequent StripPoolBlind
noncomputable section
variable {n : ℕ}
open StripPoolWindow
def reachable (r : Rule n) := ∀ i, i<count n → ∀ f, Ordered i (fun _ => True) f →
    Chose r f i → Can (r i (fun j => f j.val))
theorem result (a : Ready n) {r : Rule n} (h : reachable r) : Output r := by
  let s : Rule n := fun i p => if Can (r i p) then r i p else fun _ _ => True
  have ok : allowed s := by
    intro i _ p
    dsimp [s]
    split
    · assumption
    exact can a.1
  obtain ⟨f,V,o,d,e⟩ := StripPoolWindow.result a ok
  refine ⟨f,V,o,?_,e⟩
  have c (m) (l : m≤count n) : Chose r f m := by
    induction m with
    | zero => simp [Chose]
    | succ m ih =>
      have b := ih (by omega)
      have om : Ordered m (fun _ => True) f :=
        ⟨fun i u => o.1 i (by omega),fun j v => o.2 j (by omega)⟩
      intro i hi
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|u
      · have w := d i l
        rw [show s i (fun j => f j.val)=r i (fun j => f j.val) from if_pos (h i l f om b)] at w
        exact w
      exact b i u
  exact c _ le_rfl
theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, 2^128≤n ∧ ∀ r : Rule n,reachable r → Output r :=
  (StripPoolFork.forced bad).mono fun _ h => ⟨h.1,fun _ p => result h p⟩
#print axioms result
#print axioms forced
end
end RightOnline
