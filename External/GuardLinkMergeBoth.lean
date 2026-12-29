-- Lean 4.30.0-rc2. The same partners simultaneously merge on both sides of every column.
import GuardLinkMergeRoom
namespace GuardLinkMergeBoth
open ForestGateFamily IslandPortRatioLotDual StripPoolSample GuardDualTable
open Clock24 CrossScale Finset Classical ForestLotShare StripPoolPolicy
open ForestLotDescent StripPoolShieldHistory StripPoolOnline IslandPortRatioLotShield Filter GateTest
open GuardLinkMergeArm GuardLinkMergeCode GuardLinkFlowReal
noncomputable section
variable {n : ℕ} {f : ℕ → Sample n} {S : Finset ℕ} {D : ℕ → Data n}

def Sync (S : Finset ℕ) (D : ℕ → Data n) :=
  ∃ U⊆S,2^(78*height n/1000)<U.card ∧ ∃ t : Times n,
    (∀ i∈U,∀ j∈U,Together (D i) (D j) t) ∧
    ∀ i∈U,∀ j∈U,∀ l m,∀ p q : ℕ,run ((D i).z l) p≠run ((D j).v m) q

theorem both (a : 2^128≤n) (h : Bundle f S D) : Sync S D := by
  obtain ⟨V,s,l,g⟩ := rows a h
  have ex (i) (I : i∈V) (j : Fin (n+1)) (b : Bool) := hit (g i I) j b
  choose! T r using ex
  let F := fun i => GuardLinkMergeCode.key (D i) (T i)
  let W := fun c => V.filter (fun i => F i=c)
  have G : ∃ c,2^(78*height n/1000)<(W c).card := by
    by_contra! m
    have b := GuardLinkMergeRoom.room a V (h.1.symm.trans_le l)
    have sub : V⊆univ.biUnion W := fun i I => mem_biUnion.mpr ⟨_,mem_univ _,mem_filter.mpr ⟨I,rfl⟩⟩
    apply b.not_ge
    rw [←card_univ,←smul_eq_mul]
    exact (card_le_card sub).trans (card_biUnion_le.trans (sum_le_card_nsmul _ _ _ (fun c _ => m c)))
  obtain ⟨c,w⟩ := G
  obtain ⟨v,A⟩ := card_pos.mp ((Nat.two_pow_pos _).trans w)
  have sub : W c⊆S := (filter_subset ..).trans s
  have ok (i) (I : i∈W c) := (h.2.1 i (sub I)).2.1
  have pair (i) (I : i∈W c) := decode a (ok v A) (ok i I)
    (r v (mem_filter.mp A).1) (r i (mem_filter.mp I).1)
    ((mem_filter.mp A).2.trans (mem_filter.mp I).2.symm)
  refine ⟨W c,sub,w,T v,?_,?_⟩
  · intro i I j J
    have e := pair i I
    have d := pair j J
    refine ⟨?_,e.2.1.symm.trans d.2.1,?_⟩
    · intro k
      obtain ⟨a,b,c,f,g⟩ := e.1 k
      obtain ⟨u,m,l,x,y⟩ := d.1 k
      exact ⟨a.symm.trans u,b.symm.trans m,c.symm.trans l,f.symm.trans x,g.symm.trans y⟩
    intro k b
    obtain ⟨_,l,y,o⟩ := e.2.2 k b
    obtain ⟨_,m,z,p⟩ := d.2.2 k b
    exact ⟨l,m,y.symm.trans z,o.symm.trans p⟩
  intro i I j J l m p q eq
  obtain ⟨_,_,_,_,_,_,yes,_⟩ := (ok i I).2 l
  obtain ⟨_,_,_,_,_,_,_,no⟩ := (ok j J).2 m
  have y := (WordCover.reach _ p).mp yes
  rw [eq] at y
  exact no ((WordCover.reach _ q).mpr y)

theorem forced (bad : ∃ x,0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop,2^128≤n ∧ ∃ f,History (count n) f ∧ Chose (rule n) f (count n) ∧
      ∃ S D,Bundle f S D ∧ Diffuse S D ∧ Sync S D := by
  apply (ForestLotShare.forced bad).mono
  rintro n ⟨a,f,o,h,S,D,t,_,w⟩
  exact ⟨a,f,o,h,S,D,t,w,both a t⟩
#print axioms forced
end
end GuardLinkMergeBoth
