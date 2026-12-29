import ForestTwinResult

namespace ForestRangePairs
open ForestGateFamily Finset ForestOddTight

theorem pairs {n : ℕ} {A : Finset ℕ} (h : 2^128≤n) (H : ∀ q∈A,q<2^gate n)
    (B : 2^(gate n-89*height n/1000000)<A.card) :
    ∃ d<2^(90*height n/1000000),0<d ∧
      2^(gate n-180*height n/1000000)<(A.filter fun q=>q+d∈A).card := by
  let r := 90*height n/1000000
  let D := 2^r
  let W := (range D).erase 0
  let P := fun d => A.filter fun q => q+d∈A
  let V := W.biUnion P
  let S := A \ V
  have size := (scale h).1
  unfold IslandPortRatioFutureScale.E at size
  have le : r≤gate n := by unfold r gate IslandPortRatioRelayTop.top; omega
  have dp : 0<D := Nat.two_pow_pos _
  have sep {x y : ℕ} (X : x∈S) (Y : y∈S) (e : x/D=y/D) : y≤x := by
    by_contra! l
    have lt : y-x<D := by
      have u := Nat.mod_add_div x D
      have v := Nat.mod_add_div y D
      rw [e] at u
      have := Nat.mod_lt y dp
      omega
    apply (mem_sdiff.mp X).2
    exact mem_biUnion.mpr ⟨y-x,mem_erase.mpr ⟨by omega,mem_range.mpr lt⟩,
      mem_filter.mpr ⟨(mem_sdiff.mp X).1,by rw [Nat.add_sub_of_le l.le];exact (mem_sdiff.mp Y).1⟩⟩
  have cap : S.card≤2^(gate n-r) := by
    rw [←card_range (2^(gate n-r))]
    apply card_le_card_of_injOn (fun q => q/D)
    · intro q Q
      apply mem_range.mpr
      rw [Nat.div_lt_iff_lt_mul dp]
      unfold D
      rw [←pow_add,Nat.sub_add_cancel le]
      exact H q (mem_sdiff.mp Q).1
    intro x X y Y e
    exact le_antisymm (sep Y X e.symm) (sep X Y e)
  by_contra! bad
  have cost : V.card≤D*2^(gate n-180*height n/1000000) := by
    apply card_biUnion_le.trans
    apply le_trans (sum_le_sum (g:=fun _ => 2^(gate n-180*height n/1000000)) ?_)
    · rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((card_le_card (erase_subset ..)).trans (card_range D).le)
    intro d I
    obtain ⟨ne,L⟩ := mem_erase.mp I
    exact bad d (mem_range.mp L) (Nat.pos_of_ne_zero ne)
  have total : A.card≤S.card+V.card := by
    apply le_trans _ (card_union_le S V)
    exact card_le_card (fun x X => mem_union.mpr (or_iff_not_imp_right.mpr fun nx => mem_sdiff.mpr ⟨X,nx⟩))
  apply B.not_ge
  apply total.trans
  apply (Nat.add_le_add cap cost).trans
  unfold D
  rw [←pow_add]
  let z := gate n-89*height n/1000000-1
  have g : 0<gate n-89*height n/1000000 := by unfold gate IslandPortRatioRelayTop.top; omega
  have f : gate n-r≤z ∧ r+(gate n-180*height n/1000000)≤z := by
    unfold z r gate IslandPortRatioRelayTop.top
    omega
  apply le_trans (Nat.add_le_add (Nat.pow_le_pow_right (by decide : 0<2) f.1)
    (Nat.pow_le_pow_right (by decide : 0<2) f.2))
  rw [←mul_two,←pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by unfold z;omega)

open Lean in
run_cmd do
  let n := `ForestRangePairs.pairs
  let some ci := (← getEnv).find? n | throwError "Missing {n}"
  let axs ← collectAxioms n
  unless axs.all (fun ax => [`propext,`Quot.sound,`Classical.choice].contains ax) do
    throwError "Unexpected axioms {n} {axs}"
  for dep in #[`ForestOddTight.scale,`Finset.card_biUnion_le,`Finset.card_le_card_of_injOn] do
    unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
  logInfo m!"Checked {n} {axs}"
end ForestRangePairs
