-- Lean 4.30.0-rc2. Keep the exact row fee so the original cut and offset 14 apply at all clocks.
import StripLooseConflict
namespace StripLoosePrice
open ForestGateFamily GuardPackShape IslandPortDigitAfter StripLooseConflict
open ForestLateScale GuardDualTable Finset Classical
noncomputable section
variable {n : ℕ} {S : Finset ℕ} {F : ℕ → Data n}
def budget (n : ℕ) := exponent n + (n+1) + 1
theorem slack (a : 2^128≤n) :
    budget n + 1 + ForestLateSelect.fee n ≤ ForestDualGate.bits n ∧
    97*height n/100 ≤ budget n ∧ budget n≤971*height n/1000 := by
  have c : clock ((n+2)^6) ≤ 6*(n+2)+3 := by
    apply (Nat.log2_lt (by positivity : 7*(n+2)^6≠0)).mpr
    rw [pow_add,pow_mul']
    have z := Nat.pow_le_pow_left (Nat.lt_two_pow_self : n+2<2^(n+2)).le 6
    have := Nat.pow_pos (show 0<n+2 by omega) (n:=6)
    omega
  have l : 1000000≤n := by omega
  have gap := (IslandPortGateLists.scale a ForestDualRows.last).2.2.2.2.1
  have z := Nat.pow_le_pow_left (show n+1≤n+2 by omega) 6
  have v : (5*(n+2)^6+100+(40*(6*(n+2)+3)+100)*(n+1))*10000 ≤ (n+1)^6*50001 := by
    clear c gap z a
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le l
    ring_nf;omega
  have g : StripLoosePair.fee n + (n+1) + 10 + ForestLateSelect.fee n ≤ (n+1)^6/10000 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<10000)).mpr
    unfold StripLoosePair.fee StripLooseKey.amount ForestLateSelect.fee ForestLateTags.fee
      ForestBucketBudget.charge GuardDualStrip.extraFee GuardDualSync.fee width base
    linarith only [v,Nat.sub_add_cancel z,c,Nat.mul_le_mul_right (n+1) c,
      Nat.mul_le_mul_right (n+1) gap,Nat.zero_le ((6*(n+2)+3)*(n+1)),Nat.zero_le n]
  obtain ⟨p,q,_⟩ := IslandPortGateNormal.shape (n:=n) (by omega)
  unfold budget exponent StripLoosePair.charge cut last ForestDualGate.bits IslandPortGateNormal.lower
  unfold height extra at *
  omega

def flagged (S : Finset ℕ) (F : ℕ → Data n) := S.filter fun i => ¬Clear (F i)
theorem loss (a : 2^128≤n) (f : ForestLateTable.Kept S F) :
    (flagged S F).card ≤ 2^budget n := by
  let Q := fun q : Fin (n+1) × Bool => S.filter fun i =>
    StripLoosePair.Conflict n (GuardDualSlope.out (F i) q.1 q.2)
  have b (q) : (Q q).card ≤ 2^exponent n := by
    let y := fun i => GuardDualSlope.out (F i) q.1 q.2
    have e : Set.InjOn y S := by
      have t := ForestCoreSync.matching f.1.1.1.1 q.1 q.1
      unfold y GuardDualSlope.out
      split
      · exact t.2
      exact t.1
    rw [← card_image_of_injOn (e.mono (coe_subset.mpr (show Q q ⊆ S from filter_subset ..)))]
    apply StripLooseConflict.bound a
    intro x w
    obtain ⟨i,r,rfl⟩ := mem_image.mp w
    exact (mem_filter.mp r).2
  have s : flagged S F ⊆ univ.biUnion Q := by
    intro i v
    obtain ⟨u,t⟩ := mem_filter.mp v
    unfold Clear at t
    push Not at t
    obtain ⟨j,y,w⟩ := t
    exact mem_biUnion.mpr ⟨(j,y),mem_univ _,mem_filter.mpr ⟨u,w⟩⟩
  have h := (card_le_card s).trans (card_biUnion_le.trans
    (sum_le_card_nsmul _ _ _ (fun q _ => b q)))
  rw [card_univ,smul_eq_mul,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at h
  rw [budget,pow_succ,pow_add (2:ℕ) (exponent n),mul_assoc,mul_comm (2^exponent n)]
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right 2 Nat.lt_two_pow_self.le))

theorem trim (a : 2^128≤n) (f : ForestLateTable.Kept S F)
    (p : 2^ForestDualGate.bits n<(S.card+1)*2^ForestLateSelect.fee n) :
    ∃ U⊆S, ForestLateTable.Kept U F ∧ 2^(97*height n/100)≤U.card ∧ ∀ i∈U, Clear (F i) := by
  let U := S \ flagged S F
  have sub : U⊆S := sdiff_subset
  obtain ⟨t,m,_⟩ := slack a
  have l := (Nat.pow_le_pow_right (by decide : 0<2) t).trans_lt p
  rw [pow_add (2:ℕ) (budget n+1)] at l
  have count := Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right l)
  rw [pow_succ] at count
  obtain ⟨W,b,g⟩ := f.2.2.2
  refine ⟨U,sub,⟨ForestLateIntersect.restrict f.1 sub,fun i u => f.2.1 i (sub u),
    fun i u k v => f.2.2.1 i (sub u) k (sub v),W,sub.trans b,g⟩,?_,?_⟩
  · apply (Nat.pow_le_pow_right (by decide : 0<2) m).trans
    unfold U
    rw [card_sdiff_of_subset (show flagged S F ⊆ S from filter_subset ..)]
    have := loss a f;omega
  intro i v
  exact of_not_not fun q => (mem_sdiff.mp v).2 (mem_filter.mpr ⟨sub v,q⟩)
#print axioms slack
#print axioms loss
#print axioms trim
end
end StripLoosePrice
