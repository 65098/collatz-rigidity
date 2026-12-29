import ForestLateScale
import ForestLateIntersect
import ForestLateDistance
import IslandPortRatioProduct

namespace ForestLateJoint
open GuardDualTable ForestGateFamily ForestDualGate GateTest Finset Classical Filter
open ForestLateScale ForestBucketGrid ForestBucketBudget
open GuardDualLate (Far)
open CrossScale (run)
variable {n : ℕ}

def All (F : Data n) := ∀ t≤last n, Far (2^cut n t) (2^t) F

theorem trim {S : Finset ℕ} {D : ℕ → Data n} (a : 2^128≤n) (g : Uniform S D)
    (h : 2^bits n < (S.card+1)*2^charge n) :
    ∃ U⊆S, Uniform U D ∧ (∀ i∈U, All (D i)) ∧ 2^bits n < (U.card+1)*2^(charge n+1) := by
  have select (t : ℕ) (l : t≤last n) :
      ∃ U⊆S, (∀ i∈U, Far (2^cut n t) (2^t) (D i)) ∧ S.card≤U.card+cost n := by
    have p : 2^height n ≤ 2^cut n t*2^(height n-cut n t) := by
      rw [← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      omega
    obtain ⟨U,m,_,q,e⟩ := ForestLateWindow.trim g.1 (Nat.two_pow_pos _) p (2^t)
    exact ⟨U,m,q,e.trans (Nat.add_le_add_left (point l) _)⟩
  obtain ⟨U,m,w,f,e⟩ := ForestLateIntersect.trim g (last n) (cost n)
    (fun t => Far (2^cut n t) (2^t)) select
  refine ⟨U,m,w,f,?_⟩
  have v := ForestLateScale.budget a
  rw [pow_succ 2 (charge n)] at v ⊢
  linarith only [h,v,Nat.mul_le_mul_right (2^charge n) e]

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∃ (S : Finset ℕ) (D : ℕ → Data n), Uniform S D ∧
      (∀ i∈S, All (D i)) ∧ 2^bits n < (S.card+1)*2^(charge n+1) := by
  apply ((ForestBucketGrid.forced bad).and_eventually (eventually_ge_atTop (2^128))).mono
  rintro n ⟨⟨S,D,g,h⟩,a⟩
  obtain ⟨U,_,w,f,e⟩ := ForestLateJoint.trim a g h
  exact ⟨U,D,w,f,e⟩

theorem adjacent {F : Data n} (d : Ok F) (j : Fin (n+1)) :
    F.h j+min (o F j) (p F j)+2 ≤ height n+2*(o F j+1)*(p F j+1) := by
  obtain ⟨_,b,f,g,_⟩ := d.2 j
  have e := (mem_filter.mp (StripGateDual.edgeOf (mem_filter.mp b).1)).2
  exact IslandPortRatioProduct.landing e.1 (fun h => e.2.2 (h.mp e.2.1)) f g

theorem distance {F : Data n} (a : 2^128≤n) (d : Ok F) (f : All F)
    {t : ℕ} (b : t≤last n) {j l : Fin (n+1)} (h : F.h l+9≤F.h j)
    {u v : ℕ} (e : u≤2^t) (g : v≤2^t)
    (p : ∀ i<u, 2*(2^cut n t*2^t)≤run (F.z j) i)
    (q : ∀ i<v, 2*(2^cut n t*2^t)≤run (F.v l) i) :
    run (F.z j) u+2^t<run (F.v l) v ∨ run (F.v l) v+2^t<run (F.z j) u := by
  have bound : 2^cut n t*2^t ≤ ForestLateBudget.K n*ForestLateBudget.T n := by
    apply Nat.mul_le_mul _ (Nat.pow_le_pow_right (by decide) b)
    apply Nat.pow_le_pow_right (by decide)
    unfold cut last at *
    omega
  apply GuardDualDistance.wide
    (ForestLateDistance.last (bound.trans (ForestLateDistance.start a d j).1) p)
    (ForestLateDistance.last (bound.trans (ForestLateDistance.start a d l).2) q)
  intro m
  exact f t b j l h ⟨u,e,v,g,fun i r => (Nat.mul_le_mul_left _ e).trans (by have := p i r;omega),
    fun i r => (Nat.mul_le_mul_left _ g).trans (by have := q i r;omega),m⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestLateJoint.forced, #[`ForestBucketGrid.forced, `ForestLateJoint.trim]),
      (`ForestLateJoint.trim, #[`ForestLateWindow.trim, `ForestLateScale.point,
        `ForestLateIntersect.trim, `ForestLateScale.budget]),
      (`ForestLateJoint.adjacent, #[`StripGateDual.edgeOf, `IslandPortRatioProduct.landing]),
      (`ForestLateJoint.distance, #[`GuardDualDistance.wide, `ForestLateDistance.last, `ForestLateDistance.start])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestLateJoint
