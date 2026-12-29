-- Lean 4.30.0-rc2. Remove the old residue labels, absorbing the diameter cost.
import StripFuzzyBand
namespace StripFuzzyCount
open GuardLinkScale GuardDualTable GuardDualSlope GuardDualFuture ForestGateFamily
open ForestLateScale StripLoose GuardPackShape Finset Classical StripFuzzyBand
noncomputable section
variable {n : ℕ} {S : Finset ℕ}
abbrev Key (n : ℕ) := GuardDualSync.Code n × GuardDualStrip.Key n
abbrev Index (n : ℕ) := (Bool × Col n × Col n) × (Col n × Col n) × Fin (last n+1) ×
  Key n × Key n
def stamp (X : Data n) : Key n := (GuardDualSync.key X,GuardDualStrip.record X)
def mark (X Y : Data n) (A : Anchor n) (j k : Col n) (t : Fin (last n+1)) : Index n :=
  ((A.side,A.r,A.s),(j,k),t,stamp X,stamp Y)
theorem base {F : ℕ → Data n} {q : Key n} (d : ∀ i∈S, Ok (F i))
    (h : ∀ i∈S,stamp (F i)=q) : Base S F :=
  ⟨⟨d,fun i u k v => GuardDualSync.decode (d i u) (d k v)
      (congrArg Prod.fst ((h i u).trans (h k v).symm))⟩,
    fun i u k v => GuardDualStrip.decode (d i u) (d k v)
      (congrArg Prod.snd ((h i u).trans (h k v).symm))⟩

theorem entries (n : ℕ) :
    Fintype.card (Index n)*2^price n ≤ 2^StripLooseConflict.exponent n := by
  let C := Fintype.card (Bool × Col n × Col n)
  have b : 0<C := by unfold C;simp only [Col,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool];positivity
  have h : Fintype.card (Index n)*(stride n*stride n) ≤ Fintype.card (StripLoosePair.Index n) := by
    apply (Nat.le_mul_of_pos_right _ (show 0<C*C by positivity)).trans
    unfold C
    simp only [Index,Key,StripLoosePair.Index,StripLooseKey.Token,Fintype.card_prod,Fintype.card_fin]
    exact le_of_eq (by ring)
  have e : 2^price n ≤ (stride n*stride n)*2^StripLoosePair.charge n := by
    rw [stride,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold StripFuzzyBand.price StripLoosePair.charge;omega)
  apply (Nat.mul_le_mul_left _ e).trans
  rw [← mul_assoc,StripLooseConflict.exponent,pow_add 2 (StripLoosePair.fee n)]
  exact Nat.mul_le_mul_right _ (h.trans (StripLoosePair.entries n))

theorem bound (a : 2^128≤n) (h : ∀ x∈S, Conflict n x) : S.card≤2^StripLooseConflict.exponent n := by
  have pick (i) (u : i∈S) : ∃ X Y : Data n, ∃ A j k t, Hurt i X Y A j k t := h i u
  letI : Nonempty (Data n) := ⟨⟨0,0,0,0,0,0⟩⟩
  letI : Nonempty (Anchor n) := ⟨⟨0,0,false⟩⟩
  choose! F G A j k t y using pick
  let V := fun q => S.filter (fun i => mark (F i) (G i) (A i) (j i) (k i) (t i)=q)
  have small (q : Index n) : (V q).card≤2^price n := by
    let B : Anchor n := ⟨q.1.2.1,q.1.2.2,q.1.1⟩
    have uniform (i) (u : i∈V q) :
        Hurt i (F i) (G i) B q.2.1.1 q.2.1.2 q.2.2.1 ∧
        stamp (F i)=q.2.2.2.1 ∧ stamp (G i)=q.2.2.2.2 := by
      obtain ⟨s,e⟩ := mem_filter.mp u
      unfold B
      rw [← e]
      exact ⟨y i s,rfl,rfl⟩
    have p (i) (u : i∈V q) := (uniform i u).1
    exact single a (base (fun i u => (p i u).1) (fun i u => (uniform i u).2.1))
      (base (fun i u => (p i u).2.1) (fun i u => (uniform i u).2.2)) p
  have s : S⊆univ.biUnion V := fun i u => mem_biUnion.mpr
    ⟨_,mem_univ _,mem_filter.mpr ⟨u,rfl⟩⟩
  have b := (card_le_card s).trans (card_biUnion_le.trans (sum_le_card_nsmul _ _ _ (fun q _ => small q)))
  rw [card_univ,smul_eq_mul] at b
  exact b.trans (entries n)

theorem exactClear {F : Data n} (w : Clear F) : StripLooseConflict.Clear F := by
  rintro j b ⟨X,Y,A,l,k,t,d,f,e,h,u,v,q⟩
  apply w j b
  refine ⟨X,Y,A,l,k,⟨t,Nat.lt_succ_of_le u⟩,d,f,⟨?_,?_,v⟩,q⟩
  · rw [e];unfold StripFuzzySpan.Around;omega
  rw [h];unfold StripFuzzySpan.Around;omega
#print axioms entries
#print axioms bound
#print axioms exactClear
end
end StripFuzzyCount
