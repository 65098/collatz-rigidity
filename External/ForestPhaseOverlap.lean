import ForestPhaseCore

namespace ForestPhaseOverlap
open ForestGateFamily ForestOddTight Finset CrossScale

theorem overlap {n u : ℕ} {A:Finset ℕ} (h:2^128≤n)
    (inj:Set.InjOn (fun x=>(x%2^(height n/3),run x u)) A)
    (D:∀ x∈A,2^(gate n-41*height n/1000000)≤(A.filter fun y=>y%2^(height n/3)=x%2^(height n/3)).card ∧
      2^(height n/3-41*height n/1000000)≤(A.filter fun y=>run y u=run x u).card)
    (x) (X:x∈A) :
    ∃ j<2^(height n/3),j≠x%2^(height n/3) ∧ ∃ V:Finset ℕ,2^(gate n-83*height n/1000000)<V.card ∧
      ∀ z∈V,∀ i∈({x%2^(height n/3),j}:Finset ℕ),∃ y∈A,y%2^(height n/3)=i ∧ run y u=z := by
  let r := height n/3
  let e := 41*height n/1000000
  have price : 2^r*2^(gate n-83*height n/1000000)<2^(gate n-e)*(2^(r-e)-1) := by
    have size := (scale h).1
    unfold IslandPortRatioFutureScale.E at size
    have a : 0<r-e := by unfold r e; omega
    have b : 2^(r-e-1) ≤ 2^(r-e)-1 := by
      have := Nat.two_pow_pos (r-e-1)
      rw [show 2^(r-e)=2^(r-e-1)*2 by rw [←pow_succ,Nat.sub_add_cancel a]]
      omega
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_left _ b)
    rw [←pow_add,←pow_add]
    apply Nat.pow_lt_pow_right (by decide)
    unfold r e gate IslandPortRatioRelayTop.top
    omega
  have swap : Set.InjOn (fun i => (run i u,i%2^r)) A :=
    fun _ I _ J eq => inj I J (congrArg Prod.swap eq)
  obtain ⟨j,J,ne,b⟩ := ForestOddOverlap.overlap (fun i => run i u) (fun i => i%2^r)
    _ _ _ _ swap (fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos _))
    (fun i I => (D i I).2) x X (D x X).1 price
  let B := A.filter fun y => y%2^r=x%2^r ∧ ∃ w∈A,run w u=run y u ∧ w%2^r=j
  refine ⟨j,J,ne,B.image (fun y => run y u),?_,?_⟩
  · apply lt_of_lt_of_eq b
    symm
    apply card_image_of_injOn
    intro y Y z Z eq
    obtain ⟨a,c,_⟩ := mem_filter.mp Y
    obtain ⟨d,f,_⟩ := mem_filter.mp Z
    exact inj a d (Prod.ext (c.trans f.symm) eq)
  intro z Z i I
  obtain ⟨y,Y,rfl⟩ := mem_image.mp Z
  obtain ⟨a,c,w,W,g,q⟩ := mem_filter.mp Y
  rcases mem_insert.mp I with rfl|m
  · exact ⟨y,a,c,rfl⟩
  · exact ⟨w,W,q.trans (mem_singleton.mp m).symm,g⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestPhaseOverlap.overlap, #[`ForestOddOverlap.overlap,`ForestOddTight.scale,`Finset.card_image_of_injOn])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestPhaseOverlap
