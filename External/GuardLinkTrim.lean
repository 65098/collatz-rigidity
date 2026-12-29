-- Lean 4.30.0-rc2. All gates and all column pairs on one actual joined population.
import GuardLinkNear
import ForestLateScale
namespace GuardLinkTrim
open GuardLinkScale GuardDualTable GuardDualShift GuardDualFuture ForestGateFamily
open Classical Finset ForestLateTable ForestLateScale ForestDualGate
noncomputable section
variable {n : ℕ} {S U : Finset ℕ} {F G : ℕ → Data n} {A : Anchor n}
def Good (A : Anchor n) (X Y : Data n) :=
  ∀ t≤last n,∀ j l, Offset A j l 14 X Y → ¬Near (2^cut n t) (2^t) (X.z j) (Y.v l)
def bad (S U : Finset ℕ) (F G : ℕ → Data n) (A : Anchor n) :=
  (GuardLinkScale.join S U F G A).filter fun i => ¬Good A (F i.1) (G i.2)
theorem bound (f : Ordered S F) (g : Ordered U G) (A : Anchor n) :
    (bad S U F G A).card≤(last n+1)*cost n := by
  let W := GuardLinkScale.join S U F G A
  let V := fun t (q : Col n × Col n) => W.filter fun i =>
    Offset A q.1 q.2 14 (F i.1) (G i.2) ∧
    Near (2^cut n t) (2^t) ((F i.1).z q.1) ((G i.2).v q.2)
  let H := fun t => univ.biUnion (V t)
  have h (t) (l : t≤last n) : (H t).card≤cost n := by
    have m (q : Col n × Col n) :
        (V t q).card ≤ (2*2^t+1)*7*(3*2^(height n-cut n t)+1) := by
      by_cases e : (V t q).Nonempty
      · obtain ⟨i,u⟩ := e
        obtain ⟨v,b,_⟩ := mem_filter.mp u
        have z : 2^height n≤2^cut n t*2^(height n-cut n t) := by
          rw [← pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)
        apply le_trans _ (GuardLinkNear.count f g v b (Nat.two_pow_pos _) z (2^t))
        exact card_le_card (fun i a => mem_filter.mpr ⟨(mem_filter.mp a).1,(mem_filter.mp a).2.2⟩)
      simp [not_nonempty_iff_eq_empty.mp e]
    apply le_trans _ (point l)
    apply card_biUnion_le.trans
    have z := sum_le_card_nsmul univ (fun q => (V t q).card) _ (fun q _ => m q)
    simpa only [Col,smul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_fin,pow_two] using z
  have sub : bad S U F G A ⊆ (range (last n+1)).biUnion H := by
    intro i v
    obtain ⟨q,b⟩ := mem_filter.mp v
    unfold Good at b
    push Not at b
    obtain ⟨t,l,j,k,w,z⟩ := b
    exact mem_biUnion.mpr ⟨t,mem_range.mpr (Nat.lt_succ_of_le l),mem_biUnion.mpr
      ⟨(j,k),mem_univ _,mem_filter.mpr ⟨q,w,z⟩⟩⟩
  apply ((card_le_card sub).trans card_biUnion_le).trans
  have z := sum_le_card_nsmul (range (last n+1)) (fun t => (H t).card) (cost n)
    (fun t l => h t (Nat.le_of_lt_succ (mem_range.mp l)))
  simpa only [card_range,smul_eq_mul] using z

theorem retain (a : 2^128≤n) (f : Kept S F) (g : Kept U G) (A : Anchor n)
    (r : 2^bits n < ((GuardLinkScale.join S U F G A).card+1)*2^ForestBucketBudget.charge n) :
    ∃ V⊆GuardLinkScale.join S U F G A, (∀ i∈V,Good A (F i.1) (G i.2)) ∧
      2^bits n < (V.card+1)*2^(ForestBucketBudget.charge n+1) := by
  let W := GuardLinkScale.join S U F G A
  let V := W \ bad S U F G A
  refine ⟨V,sdiff_subset,fun i u => ?_,?_⟩
  · by_contra e
    exact (mem_sdiff.mp u).2 (mem_filter.mpr ⟨(mem_sdiff.mp u).1,e⟩)
  have sub : W ⊆ V ∪ bad S U F G A := by
    intro i u
    by_cases h : i∈bad S U F G A
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨u,h⟩)
  have e := ((card_le_card sub).trans (card_union_le ..)).trans
    (Nat.add_le_add_left (bound f.1.1 g.1.1 A) _)
  have z := ForestLateScale.budget a
  change 2^bits n < (W.card+1)*2^ForestBucketBudget.charge n at r
  rw [pow_succ 2 (ForestBucketBudget.charge n)] at z ⊢
  linarith only [z,r,Nat.mul_le_mul_right (2^ForestBucketBudget.charge n) e]
#print axioms bound
#print axioms retain
end
end GuardLinkTrim
