import ForestOddLinear

namespace ForestOddTight
open ForestGateFamily GuardDualTable IslandPortRatioRelayMatch IslandPortRatioRelayDrop
open Finset FloorVisits Clock24 Classical IslandPortRatioFutureScale

def gate (n : ℕ) := IslandPortRatioRelayTop.top n-height n/3+height n/1000000

theorem scale {n : ℕ} (h : 2^128≤n) :
    100000000000000*E n ≤ height n ∧ 5*height n+1 ≤ 2^E n ∧
    2*1000000*stop n ≤ height n := by
  have b : 100000000000000*E n ≤ height n := by
    unfold E height
    rw [Nat.le_div_iff_mul_le (by decide : 0<10)]
    have p : 100000≤n := by omega
    clear h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le p
    ring_nf;omega
  have v := (bounds h).2.1
  have c := ForestReversePrice.cap h
  have d : 8≤E n := by unfold E;omega
  unfold IslandPortRatioDirectCost.ticks at v
  exact ⟨b,by omega,by omega⟩

theorem room {n : ℕ} (h : 2^128≤n) :
    stop n≤gate n ∧ gate n≤IslandPortRatioRelayTop.top n ∧
    2^(IslandPortRatioRelayTop.top n+2-gate n)*(5*height n+1)≤2^(height n/3) := by
  obtain ⟨b,v,w⟩ := scale h
  have d : 8≤E n := by unfold E;omega
  unfold gate IslandPortRatioRelayTop.top
  refine ⟨by omega,by omega,?_⟩
  apply (Nat.mul_le_mul_left _ v).trans
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem price {n : ℕ} (h : 2^128≤n) :
    2^(gate n-40*height n/1000000)*(5*height n+1)^2 ≤ 2^(gate n-37*height n/1000000) := by
  obtain ⟨b,v,_⟩ := scale h
  have d : 8≤E n := by unfold E;omega
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left v 2)).trans
  rw [←pow_mul,←pow_add]
  unfold gate IslandPortRatioRelayTop.top
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem pack {n : ℕ} {D : ℕ → Data n} {U : Finset ℕ} (h : 2^128≤n)
    (rows : ForestOddResult.RankedRows D U) (hi : ∀ i∈U,∀ j d,mark (IslandPortRatioRelayTop.top n) (D i) j d≤2^(IslandPortRatioRelayTop.top n))
    (I : U.Nonempty) (j : Fin (n+1)) (d : Bool) :
    ∃ S : Finset ℕ,2^(gate n-37*height n/1000000)<S.card ∧ ∃ t≤5*height n,∃ q z,
      (∀ x∈S,Landing (2^(stop n)) x z t ∧ odds x t=q) ∧
      (∀ x∈S,∀ y∈S,x%2^(height n/3)=y%2^(height n/3)) ∧
      ∀ x∈S,x≤2^(IslandPortRatioRelayTop.top n) := by
  obtain ⟨i,H⟩ := I
  let c := IslandPortRatioRelayTop.top n
  obtain ⟨b,_,w⟩ := scale h
  have eq : c=7922*height n/10000 := rfl
  have size := (StripPoolRates.room h).1
  obtain ⟨A,sub,p,L,_⟩ := rows i H (stop n) c le_rfl (by omega) le_rfl
  obtain ⟨t,T,q,f,g⟩ := L j d
  let X := fun x => mark c (D x) j d
  have inj : Set.InjOn X A := by
    intro x a y b e
    exact g a b (congrArg (fun z => z%3^ForestTernarySync.exponent n (stop n) c) e)
  have big : 2^(height n/3+(gate n-37*height n/1000000))<(A.image X).card := by
    rw [card_image_of_injOn inj]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by unfold gate IslandPortRatioRelayTop.top;omega)) p
  obtain ⟨S,s,w,e⟩ := ForestMergePrefix.share id _ _ big
  refine ⟨S,w,t,T,q,mark (stop n) (D i) j d,?_,e,?_⟩
  · intro x a
    obtain ⟨k,K,rfl⟩ := mem_image.mp (s a)
    exact f k K
  intro x a
  obtain ⟨k,K,rfl⟩ := mem_image.mp (s a)
  exact hi k (mem_filter.mp (sub K)).1 j d

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestOddTight.scale, #[`ForestReversePrice.cap,`IslandPortRatioFutureScale.bounds]),
      (`ForestOddTight.room, #[`ForestOddTight.scale,`Nat.pow_le_pow_right]),
      (`ForestOddTight.price, #[`ForestOddTight.scale,`Nat.pow_le_pow_left]),
      (`ForestOddTight.pack, #[`ForestOddTight.scale,`ForestMergePrefix.share,`Finset.card_image_of_injOn])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestOddTight
