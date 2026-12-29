import ForestDualPacking

namespace ForestDualBounds
open StripGateClock StripGatePixel Clock24 FloorVisits Finset ForestDualGate ForestGateFamily

theorem interval {h b w x z t : ℕ} (p : x∈Good h) (v : valid h b w)
    (r : Landing (2^b) x z t) (a : 1≤w) :
    phase h w z t (odds x t) ∈ Icc (2^(w-1)) (2^w) := by
  have d := (entry p v r).2.2
  have l : w≤h+1 := by unfold valid span at v;omega
  have low : 2^(w-1) ≤ digit h w x := by
    rw [digit,Nat.le_div_iff_mul_le (Nat.two_pow_pos _),← pow_add,
      show w-1+(h+1-w)=h by omega]
    exact d.1
  have hi : digit h w x < 2^w := by
    rw [digit,Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),← pow_add,Nat.add_sub_of_le l]
    exact d.2.1
  rw [mem_Icc]
  rcases pin d l with e|e <;> omega

theorem bits_pos {n : ℕ} (a : 2^128≤n) : 1≤bits n := by
  obtain ⟨l,r,_⟩ := IslandPortGateNormal.shape (n:=n) (by omega)
  unfold bits IslandPortGateNormal.lower
  omega

open ForestDualPacking

theorem labels {n : ℕ} {T E : Finset ℕ} (a : 2^128≤n) (s : stamped n T E) :
    E ⊆ Icc (2^(bits n-1)) (2^bits n) := by
  obtain ⟨y,I,m,z,_,_,rfl,_,_,_,g,_⟩ := s
  intro v h
  obtain ⟨j,u,rfl⟩ := mem_image.mp h
  obtain ⟨l,r,b,f,_⟩ := g j u
  exact interval (mem_sdiff.mp b).1 (ForestDualGate.params a ⟨l,r⟩).1 f (bits_pos a)

theorem capacity {n R : ℕ} (a : 2^128≤n) (p : Packed n R) :
    R*(n+1) ≤ 2^(bits n-1)+1 := by
  obtain ⟨f,g,h,d⟩ := p
  have sub : (range R).biUnion g ⊆ Icc (2^(bits n-1)) (2^bits n) := by
    intro v u
    obtain ⟨i,l,t⟩ := mem_biUnion.mp u
    exact labels a (h i (mem_range.mp l)).2.2.2.1 t
  have sep : Set.PairwiseDisjoint (range R : Set ℕ) g :=
    fun i l j r e => (d i (mem_range.mp l) j (mem_range.mp r) e).2
  have sizes (i) (l : i∈range R) : (g i).card=n+1 := (h i (mem_range.mp l)).2.2.1
  have eq : 2^bits n=2^(bits n-1)*2 := by
    rw [← pow_succ,Nat.sub_add_cancel (bits_pos a)]
  have q := card_le_card sub
  rw [card_biUnion sep,Nat.card_Icc,sum_congr rfl sizes,sum_const,card_range,smul_eq_mul,eq] at q
  omega

theorem bound {n R : ℕ} (a : 2^128≤n) (p : Packed n R) : R*(n+1) ≤ 2^bits n := by
  have e : 2^bits n=2^(bits n-1)*2 := by
    rw [← pow_succ,Nat.sub_add_cancel (bits_pos a)]
  have l := Nat.two_pow_pos (bits n-1)
  have q := capacity a p
  omega

open Lean in
run_cmd do
  for (n,deps) in #[
      (`ForestDualBounds.interval, #[`StripGatePixel.entry, `StripGatePixel.pin]),
      (`ForestDualBounds.bits_pos, #[`IslandPortGateNormal.shape]),
      (`ForestDualBounds.labels, #[`ForestDualBounds.interval, `ForestDualGate.params]),
      (`ForestDualBounds.capacity, #[`ForestDualBounds.labels, `Finset.card_biUnion]),
      (`ForestDualBounds.bound, #[`ForestDualBounds.capacity])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"

end ForestDualBounds
