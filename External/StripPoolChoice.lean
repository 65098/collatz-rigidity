-- Lean 4.30.0-rc2. Postselect the actual rows on each side of ForestDoubleFork.
import StripPoolSample
namespace StripPoolChoice
open GuardDualTable GuardLinkFan GuardLinkSuffix GuardLinkCost GuardLinkCohort
open ForestCommonFan GuardLinkRestart IslandPortRatioTicks Finset Classical
open StripPoolFork StripPoolSample StripPoolCharge
noncomputable section
variable {n : ℕ} {Q : FanData n}
def Broad (P : Sample n) := Large P.1 ∧ ∃ Y⊆used P.1.R P.1.D, Y.card=costA n ∧
  ∀ y∈Y,∃ e∈P.2, e.2≠(P.1.D e.1).i ∧ low (P.1.D e.1) e.2=y
def Twin (P : Sample n) :=
  let t := n/16
  let Q := P.1
  let D := Q.D
  let F := Q.F
  let k := Q.k
  let r := Q.r
  ¬Large Q ∧ ∃ E⊆used Q.R D, E.card=2 ∧ ∃ V⊆hard F r k D Q.R t,
    Q.R.card≤V.card*2^(1+2*(t+1)) ∧
    (ticks D V (F.h k) (F.h r)).card≤n/4+(1+2*(t+1)) ∧
    ∃ W⊆V, 2^t<W.card ∧ ∃ i : ℕ → ℕ → ℕ, (∀ y∈E,
      (∀ v∈V, i y v∈(D v).S ∧ i y v≠(D v).i ∧ low (D v) (i y v)=y) ∧
      (∀ v∈V,∀ o∈V, GuardLinkFiber.seen (D v) (i y v)=GuardLinkFiber.seen (D o) (i y o)) ∧
      ∀ c≤1, Sync (depth n (F.h k)) c D (i y) W) ∧
    ∃ T⊆W, T.card=2^t+1 ∧ ∀ v∈T, (v,(D v).i)∈P.2 ∧ ∀ y∈E,(v,i y v)∈P.2

theorem broad (b : Large Q) :
    ∃ I, Rows Q I ∧ Broad (Q,I) ∧ I.card≤costA n := by
  obtain ⟨Y,s,h⟩ := le_card_iff_exists_subset_card.mp b
  have pick (y) (u : y∈Y) :
      ∃ e : ℕ × ℕ, e.1∈Q.R ∧ e.2∈(Q.D e.1).S ∧ e.2≠(Q.D e.1).i ∧ low (Q.D e.1) e.2=y := by
    obtain ⟨v,m,t⟩ := mem_biUnion.mp (s u)
    obtain ⟨i,g,z⟩ := mem_image.mp t
    exact ⟨(v,i),m,(mem_erase.mp g).2,(mem_erase.mp g).1,z⟩
  choose! f t using pick
  refine ⟨Y.image f,?_,⟨b,Y,s,h,?_⟩,card_image_le.trans h.le⟩
  · intro e u
    obtain ⟨y,v,rfl⟩ := mem_image.mp u
    exact ⟨(t y v).1,(t y v).2.1⟩
  intro y v
  exact ⟨f y,mem_image_of_mem f v,(t y v).2.2⟩
theorem twin (p : Good Q) (b : ¬Large Q) :
    ∃ I, Rows Q I ∧ Twin (Q,I) ∧ I.card≤costB n := by
  obtain ⟨_,_,_,_,_,_,h,_,q⟩ := p.2
  obtain ⟨E,e,f,V,g,c,d,W,w,m,i,s⟩ := Or.resolve_left q b
  obtain ⟨T,t,l⟩ := le_card_iff_exists_subset_card.mp m
  have sub : T⊆V := t.trans w
  have sub' : T⊆Q.R := sub.trans (g.trans sdiff_subset)
  let J := fun v => insert (v,(Q.D v).i) (E.image (fun y => (v,i y v)))
  let I := T.biUnion J
  refine ⟨I,?_,⟨b,E,e,f,V,g,c,d,W,w,m,i,s,T,t,l,?_⟩,?_⟩
  · intro x z
    obtain ⟨v,u,r⟩ := mem_biUnion.mp z
    rcases mem_insert.mp r with rfl|a
    · exact ⟨sub' u,(h v (sub' u)).2.1⟩
    obtain ⟨y,u0,rfl⟩ := mem_image.mp a
    exact ⟨sub' u,((s y u0).1 v (sub u)).1⟩
  · intro v u
    exact ⟨mem_biUnion.mpr ⟨v,u,mem_insert_self ..⟩,fun y yy =>
      mem_biUnion.mpr ⟨v,u,mem_insert_of_mem (mem_image_of_mem _ yy)⟩⟩
  have a (v) (_ : v∈T) : (J v).card≤3 := by
    apply (card_insert_le ..).trans
    exact Nat.add_le_add_right (card_image_le.trans f.le) _
  apply card_biUnion_le.trans
  apply (sum_le_card_nsmul _ _ _ a).trans
  rw [smul_eq_mul,l];exact le_rfl

#print axioms broad
#print axioms twin
end
end StripPoolChoice
