-- Lean 4.30.0-rc2. All endpoints fit into one shorter interval.
import IslandPortGateDense
namespace IslandPortGateCap
open ForestGateFamily ForestGatePacking IslandPortGateNormal IslandPortGateLists
open IslandPortGateDest IslandPortGateDense GateTest FloorVisits CrossScale Clock24 Finset Classical Filter
noncomputable section
theorem internal {n : ℕ} {T : Finset ℕ} (b : bundle n T) :
    Set.InjOn (fun x => run x (extra n)) (T : Set ℕ) := by
  obtain ⟨y,I,m,z,_,rfl,h,_,g⟩ := b
  intro x u v w e
  obtain ⟨i,p,rfl⟩ := mem_image.mp u
  obtain ⟨j,q,rfl⟩ := mem_image.mp w
  change run (z i) (extra n)=run (z j) (extra n) at e
  rw [← (h i p).2.2.2.1.1,← (h j q).2.2.2.1.1,← shifted,← shifted] at e
  rcases lt_trichotomy i j with a|a|a
  · exact (g j q i p a _ le_rfl _ le_rfl e.symm).elim
  · rw [a]
  exact (g i p j q a _ le_rfl _ le_rfl e).elim
theorem capacity {n R : ℕ} (a : 20≤n) (p : Dense n R) :
    R*(n+1)≤2^upper n := by
  obtain ⟨f,h,g⟩ := p
  let E := fun i => (f i).image (fun x => run x (extra n))
  have b : ((range R).biUnion E) ⊆ range (2^upper n) := by
    intro x t
    obtain ⟨i,u,v⟩ := mem_biUnion.mp t
    obtain ⟨z,r,rfl⟩ := mem_image.mp v
    obtain ⟨s,_,_,q⟩ := h i (mem_range.mp u)
    exact mem_range.mpr (short a (q z r).1 (Nat.le_of_lt_succ (mem_range.mp (s r))))
  have d : Set.PairwiseDisjoint (range R : Set ℕ) E := by
    intro i u j v ne
    apply disjoint_left.mpr
    intro x l r
    obtain ⟨z,o,rfl⟩ := mem_image.mp l
    obtain ⟨w,k,e⟩ := mem_image.mp r
    have l0 := mem_range.mp u
    have r0 := mem_range.mp v
    have t := same a ((h i l0).2.2.2 z o) le_rfl
    rw [← e,same a ((h j r0).2.2.2 w k) le_rfl] at t
    exact disjoint_left.mp (g i l0 j r0 ne) (mem_image_of_mem _ o) (mem_image.mpr ⟨w,k,t⟩)
  have c (i) (u : i∈range R) : (E i).card=n+1 := by
    obtain ⟨_,p,s,_⟩ := h i (mem_range.mp u)
    exact (card_image_of_injOn (internal s)).trans p
  have v := card_le_card b
  rwa [card_biUnion d,card_range,sum_congr rfl c,sum_const,card_range,smul_eq_mul] at v
#print axioms capacity
end
end IslandPortGateCap
