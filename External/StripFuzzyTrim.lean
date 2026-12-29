-- Lean 4.30.0-rc2. Same price as StripLoosePrice, now for entire neighbourhoods.
import StripFuzzyCount
namespace StripFuzzyTrim
open ForestGateFamily GuardDualTable Finset Classical
open StripLooseConflict (exponent)
open StripLoosePrice (budget slack)
open StripFuzzyBand (Clear)
noncomputable section
variable {n : ℕ} {S : Finset ℕ} {F : ℕ → Data n}
def flagged (S : Finset ℕ) (F : ℕ → Data n) := S.filter fun i => ¬Clear (F i)
theorem loss (a : 2^128≤n) (f : ForestLateTable.Kept S F) :
    (flagged S F).card ≤ 2^budget n := by
  let Q := fun q : Fin (n+1) × Bool => S.filter fun i =>
    StripFuzzyBand.Conflict n (GuardDualSlope.out (F i) q.1 q.2)
  have b (q) : (Q q).card ≤ 2^exponent n := by
    let y := fun i => GuardDualSlope.out (F i) q.1 q.2
    have e : Set.InjOn y S := by
      have t := ForestCoreSync.matching f.1.1.1.1 q.1 q.1
      unfold y GuardDualSlope.out
      split
      · exact t.2
      exact t.1
    rw [← card_image_of_injOn (e.mono (coe_subset.mpr (show Q q ⊆ S from filter_subset ..)))]
    apply StripFuzzyCount.bound a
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

#print axioms loss
#print axioms trim
end
end StripFuzzyTrim
