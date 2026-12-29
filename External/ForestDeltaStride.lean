import ForestRangePairs

-- Refinement of ForestRangePairs.pairs for positive minimum spacing.

namespace ForestDeltaStride
open ForestGateFamily Finset ForestOddTight

theorem stride {n : ℕ} {A : Finset ℕ} (h : 2^128≤n) (H : ∀ q∈A,q<2^gate n)
    (B : 2^(gate n-89*height n/1000000)<A.card) :
    ∃ d<2^(90*height n/1000000),100*height n<d ∧
      2^(gate n-180*height n/1000000)<(A.filter fun q=>q+d∈A).card := by
  let r := 90*height n/1000000
  let D := 2^r
  let M := 100*height n+1
  let W := (range D).filter fun d => 100*height n<d
  let P := fun d => A.filter fun q => q+d∈A
  let V := W.biUnion P
  let S := A \ V
  obtain ⟨size,room,_⟩ := scale h
  have fee : M≤2^(IslandPortRatioFutureScale.E n+5) := by
    rw [pow_add]
    change M≤2^IslandPortRatioFutureScale.E n*32
    unfold M
    omega
  have sz := size
  unfold IslandPortRatioFutureScale.E at size
  have le : r≤gate n := by unfold r gate IslandPortRatioRelayTop.top; omega
  have dp : 0<D := Nat.two_pow_pos _
  have sep {x y : ℕ} (X : x∈S) (Y : y∈S) (e : x/D=y/D) (m : x%M=y%M) : y≤x := by
    by_contra! l
    have gap : 100*height n<y-x := by
      have d : M ∣ y-x := (Nat.modEq_iff_dvd' l.le).mp m
      have := Nat.le_of_dvd (Nat.sub_pos_of_lt l) d
      unfold M at this
      omega
    have lt : y-x<D := by
      have u := Nat.mod_add_div x D
      have v := Nat.mod_add_div y D
      rw [e] at u
      have := Nat.mod_lt y dp
      omega
    apply (mem_sdiff.mp X).2
    exact mem_biUnion.mpr ⟨y-x,mem_filter.mpr ⟨mem_range.mpr lt,gap⟩,
      mem_filter.mpr ⟨(mem_sdiff.mp X).1,by rw [Nat.add_sub_of_le l.le];exact (mem_sdiff.mp Y).1⟩⟩
  have cap : S.card≤2^(gate n-r)*M := by
    rw [←card_range (2^(gate n-r)),←card_range M,←card_product]
    apply card_le_card_of_injOn (fun q => (q/D,q%M))
    · intro q Q
      refine mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr (Nat.mod_lt _ (Nat.succ_pos _))⟩
      rw [Nat.div_lt_iff_lt_mul dp]
      unfold D
      rw [←pow_add,Nat.sub_add_cancel le]
      exact H q (mem_sdiff.mp Q).1
    intro x X y Y e
    obtain ⟨a,b⟩ := Prod.mk.inj e
    exact le_antisymm (sep Y X a.symm b.symm) (sep X Y a b)
  by_contra! bad
  have cost : V.card≤D*2^(gate n-180*height n/1000000) := by
    apply card_biUnion_le.trans
    apply le_trans (sum_le_sum (g:=fun _ => 2^(gate n-180*height n/1000000)) ?_)
    · rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((card_le_card (filter_subset ..)).trans (card_range D).le)
    intro d I
    obtain ⟨L,ne⟩ := mem_filter.mp I
    exact bad d (mem_range.mp L) ne
  have total : A.card≤S.card+V.card := by
    apply le_trans _ (card_union_le S V)
    exact card_le_card (fun x X => mem_union.mpr (or_iff_not_imp_right.mpr fun nx => mem_sdiff.mpr ⟨X,nx⟩))
  apply B.not_ge
  apply total.trans
  apply (Nat.add_le_add (cap.trans (Nat.mul_le_mul_left _ fee)) cost).trans
  unfold D
  rw [←pow_add,←pow_add]
  let z := gate n-89*height n/1000000-1
  have g : 0<gate n-89*height n/1000000 := by unfold gate IslandPortRatioRelayTop.top; omega
  have f : gate n-r+(IslandPortRatioFutureScale.E n+5)≤z ∧ r+(gate n-180*height n/1000000)≤z := by
    unfold z r gate IslandPortRatioRelayTop.top
    omega
  apply le_trans (Nat.add_le_add (Nat.pow_le_pow_right (by decide : 0<2) f.1)
    (Nat.pow_le_pow_right (by decide : 0<2) f.2))
  rw [←mul_two,←pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by unfold z;omega)

open Lean in
run_cmd do
  let n := `ForestDeltaStride.stride
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Quot.sound,`Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestOddTight.scale,`Finset.card_biUnion_le,`Finset.card_le_card_of_injOn] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestDeltaStride
