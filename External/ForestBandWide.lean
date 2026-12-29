import ForestBandFar

-- Adapted from ForestWaitWide.wide with the stronger separation bound.

namespace ForestBandWide
open ForestGateFamily ForestOddTight Finset CrossScale

theorem wide {n u k : ℕ} {A:Finset ℕ} (h:2^128≤n)
    (inj:Set.InjOn (fun x=>(x%2^(height n/3),run x u)) A)
    (D:∀ x∈A,2^(gate n-42*height n/1000000)≤(A.filter fun y=>y%2^(height n/3)=x%2^(height n/3)).card ∧
      2^(height n/3-42*height n/1000000)≤(A.filter fun y=>run y u=run x u).card)
    (O : ∀ x∈A,Clock24.odds x (height n/3)=k) (N : A.Nonempty)
    (x) (X:x∈A) :
    ∃ j<2^(height n/3),j≠x%2^(height n/3) ∧
      2^(height n/3-44*height n/1000000)≤Nat.dist (x%2^(height n/3)) j ∧
      2^(15*height n/100)≤Nat.dist (run (x%2^(height n/3)) (height n/3)) (run j (height n/3)) ∧ ∃ V:Finset ℕ,2^(gate n-86*height n/1000000)<V.card ∧
      ∀ z∈V,∀ i∈({x%2^(height n/3),j}:Finset ℕ),∃ y∈A,y%2^(height n/3)=i ∧ run y u=z := by
  let r := height n/3
  let e := 43*height n/1000000
  have price : 2^r*2^(gate n-86*height n/1000000)<2^(gate n-42*height n/1000000)*(2^(r-e)-1) := by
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
  have K : height n/10≤k := by
    obtain ⟨z,Z⟩ := N
    refine ForestSplitSpread.lower h (lt_of_lt_of_le ?_ (D z Z).2) ?_
      (fun y Y => O y (mem_filter.mp Y).1)
    · apply Nat.pow_lt_pow_right (by decide)
      have size := (scale h).1
      unfold IslandPortRatioFutureScale.E at size
      omega
    intro y Y w W eq
    obtain ⟨ay,ey⟩ := mem_filter.mp Y
    obtain ⟨aw,ew⟩ := mem_filter.mp W
    exact inj ay aw (Prod.ext eq (ey.trans ew.symm))
  let R := fun y w : ℕ => 2^(r-44*height n/1000000)≤Nat.dist (y%2^r) (w%2^r) ∧
    2^(15*height n/100)≤Nat.dist (run (y%2^r) r) (run (w%2^r) r)
  obtain ⟨j,J,ne,b⟩ := ForestOddGoodOverlap.overlap (fun i => run i u) (fun i => i%2^r)
    R _ _ _ _ swap (fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos _))
    (ForestBandFar.far h inj K O (fun i I => (D i I).2)) x X (D x X).1 price
  let B := A.filter fun y => y%2^r=x%2^r ∧ ∃ w∈A,run w u=run y u ∧ w%2^r=j ∧ R y w
  have sep : 2^(r-44*height n/1000000)≤Nat.dist (x%2^r) j ∧
      2^(15*height n/100)≤Nat.dist (run (x%2^r) r) (run j r) := by
    obtain ⟨y,Y⟩ := card_pos.mp ((Nat.two_pow_pos _).trans b)
    obtain ⟨_,c,w,_,_,q,d⟩ := mem_filter.mp Y
    unfold R at d
    rw [c,q] at d
    exact d
  refine ⟨j,J,ne,sep.1,sep.2,B.image (fun y => run y u),?_,?_⟩
  · apply lt_of_lt_of_eq b
    symm
    apply card_image_of_injOn
    intro y Y z Z eq
    obtain ⟨a,c,_⟩ := mem_filter.mp Y
    obtain ⟨d,f,_⟩ := mem_filter.mp Z
    exact inj a d (Prod.ext (c.trans f.symm) eq)
  intro z Z i I
  obtain ⟨y,Y,rfl⟩ := mem_image.mp Z
  obtain ⟨a,c,w,W,g,q,_⟩ := mem_filter.mp Y
  rcases mem_insert.mp I with rfl|m
  · exact ⟨y,a,c,rfl⟩
  · exact ⟨w,W,q.trans (mem_singleton.mp m).symm,g⟩

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestBandWide.wide, #[`ForestOddGoodOverlap.overlap,`ForestSplitSpread.lower,`ForestBandFar.far,`ForestOddTight.scale,`Finset.card_image_of_injOn])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end ForestBandWide
