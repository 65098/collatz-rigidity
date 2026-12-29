import ForestStableFiber
import ForestStableRoom
import ForestStableSelect
namespace ForestStableDelay
open ForestGateFamily Finset Classical GuardDualTable GuardDualSlope
open IslandPortRatioDirectPack IslandPortRatioFutureAvoid Clock24 CrossScale
open IslandPortRatioFutureJoint IslandPortRatioFutureSync Filter GateTest
variable {n : ℕ} {D : ℕ → Data n}

def Delayed (D : ℕ → Data n) :=
  ∃ U⊆range (sizeN n),2^(height n/10000)<U.card ∧ Opposite D U ∧
    (∀ l c,∀ t,100*t≤99*height n → Set.InjOn (fun i => run (out (D i) l c) t) U) ∧
    ∀ i∈U,∀ j∈U,∀ l c,∀ t≥height n,
      run (out (D i) l c) t=run (out (D j) l c) t ∧
      odds (out (D i) l c) t=odds (out (D j) l c) t

theorem delay (a : 2^128≤n) (p : Pool D) (r : ∀ i<sizeN n,Stable (D i))
    (h : Joint D) : Delayed D := by
  obtain ⟨V,s,d,o,T,b,_,e,_⟩ := h
  let t := 99*height n/100
  let F := fun (j : Fin (n+1) × Bool) i => run (out (D i) j.1 j.2) t
  have small (j) (i) (I : i∈V) :
      (V.filter fun k => F j k=F j i).card≤2^(2013*height n/10000) := by
    apply ForestStableFiber.cap a p r (t:=t) (by unfold t;omega)
      ((filter_subset ..).trans s) j.1 j.2
    · intro k K m M
      exact (mem_filter.mp K).2.trans (mem_filter.mp M).2.symm
    intro k K m M
    exact (e k (mem_filter.mp K).1 m (mem_filter.mp M).1 j.1 j.2 _ (b j.1 j.2).2).2
  obtain ⟨U,u,g,z⟩ := ForestStableSelect.select V F _ _ small (by simp)
    ((ForestStableRoom.room a).trans_lt d)
  refine ⟨U,u.trans s,g,fun i I j J => o i (u I) j (u J),?_,?_⟩
  · intro l c y Y i I j J eq
    apply z (l,c) I J
    have le : y≤t := by unfold t;omega
    change run (out (D i) l c) y=run (out (D j) l c) y at eq
    unfold F
    dsimp
    rw [←Nat.add_sub_of_le le,shifted,shifted,eq]
  intro i I j J l c y Y
  exact e i (u I) j (u J) l c _ ((b l c).2.trans Y)

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,∃ D : ℕ → Data n,Pool D ∧ Joint D ∧ Delayed D := by
  apply (IslandPortRatioFutureJoint.forced bad).mono
  rintro n ⟨a,_,_,_,_,_,D,p,r,_,j⟩
  exact ⟨D,p,j,delay a.1 p r j⟩

open Lean in
run_cmd do
  for (n, deps) in #[
      (`ForestStableDelay.delay, #[`ForestStableFiber.cap, `ForestStableRoom.room,
        `ForestStableSelect.select, ``shifted]),
      (`ForestStableDelay.forced, #[`ForestStableDelay.delay, `IslandPortRatioFutureJoint.forced])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestStableDelay
