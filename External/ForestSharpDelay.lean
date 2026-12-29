import ForestSharpFiber
import ForestSharpSelect
namespace ForestSharpDelay
open ForestGateFamily Finset Classical GuardDualTable GuardDualSlope
open IslandPortRatioDirectPack IslandPortRatioFutureAvoid Clock24 CrossScale
open IslandPortRatioFutureJoint IslandPortRatioFutureSync Filter GateTest
variable {n : ℕ} {D : ℕ → Data n}

def Apart (D : ℕ → Data n) (U : Finset ℕ) :=
  ∀ i∈U,∀ j∈U,i≠j → ∀ l b k c,∀ x y : ℕ,200*x≤199*height n → 200*y≤199*height n →
    run (out (D i) l b) x≠run (out (D j) k c) y

theorem extract (a : 2^128≤n) (p : Pool D) (r : ∀ i<sizeN n,Stable (D i))
    {V : Finset ℕ} (s : V⊆range (sizeN n)) (d : 2^(2015*height n/10000)<V.card)
    (q : ∀ i∈V,∀ j∈V,∀ l b,odds (out (D i) l b) (height n)=odds (out (D j) l b) (height n)) :
    ∃ U⊆V,2^(8*height n/1000000)<U.card ∧ Apart D U := by
  let F := fun (j : (Fin (n+1) × Bool) × Fin (199*height n/200+1)) i =>
    run (out (D i) j.1.1 j.1.2) j.2.val
  have small (j) (y : ℕ) :
      (V.filter fun k => F j k=y).card≤2^(201490*height n/1000000) := by
    apply ForestSharpFiber.cap a p r (t:=j.2.val) (by have := j.2.isLt;omega)
      ((filter_subset ..).trans s) j.1.1 j.1.2
    · intro k K m M
      exact (mem_filter.mp K).2.trans (mem_filter.mp M).2.symm
    intro k K m M
    exact q k (mem_filter.mp K).1 m (mem_filter.mp M).1 _ _
  obtain ⟨U,u,g,z⟩ := ForestSharpSelect.select V F _ _ small (by simp)
    ((ForestSharpRate.wide a).trans_lt d)
  refine ⟨U,u,g,?_⟩
  intro i I j J e l b k c x y X Y
  exact z i I j J e ((l,b),⟨x,by omega⟩) ((k,c),⟨y,by omega⟩)

def Late (D : ℕ → Data n) :=
  ∃ U⊆range (sizeN n),2^(8*height n/1000000)<U.card ∧ Apart D U ∧ Opposite D U ∧
    ∀ i∈U,∀ j∈U,∀ l c,∀ t≥height n,
      run (out (D i) l c) t=run (out (D j) l c) t ∧
      odds (out (D i) l c) t=odds (out (D j) l c) t

theorem delay (a : 2^128≤n) (p : Pool D) (r : ∀ i<sizeN n,Stable (D i))
    (h : Joint D) : Late D := by
  obtain ⟨V,s,d,o,T,b,_,e,_⟩ := h
  obtain ⟨U,u,g,z⟩ := extract a p r s d (fun i I j J l c => (e i I j J l c _ (b l c).2).2)
  exact ⟨U,u.trans s,g,z,fun i I j J => o i (u I) j (u J),
    fun i I j J l c y Y => e i (u I) j (u J) l c _ ((b l c).2.trans Y)⟩

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,∃ D : ℕ → Data n,Pool D ∧ Joint D ∧ Late D := by
  apply (IslandPortRatioFutureJoint.forced bad).mono
  rintro n ⟨a,_,_,_,_,_,D,p,r,_,j⟩
  exact ⟨D,p,j,delay a.1 p r j⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestSharpDelay.extract, #[`ForestSharpFiber.cap, `ForestSharpSelect.select, `ForestSharpRate.wide]),
      (`ForestSharpDelay.delay, #[`ForestSharpDelay.extract]),
      (`ForestSharpDelay.forced, #[`IslandPortRatioFutureJoint.forced, `ForestSharpDelay.delay])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestSharpDelay
