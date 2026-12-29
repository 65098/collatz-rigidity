import FloorTransferHit
import FloorCanonical
import Q3FiniteTree
import RecordShare
import UnitUniform
import EventualFloorFlow

/-! At a fixed lower exit, the first-arrival clocks of all simultaneous
upper-exit sources agree. No factor for the number of clocks is needed. -/
namespace FloorTransferLow
open scoped Classical
open Finset Q1Retention FloorAtomTail FloorCanonical EventualFloorFlow
open PeriodMoment UnitUniform
noncomputable section
variable {N M d i x b : ℕ} {E U : Finset ℕ}

def exits (N x : ℕ) := (range N).filter (fun b => exit N b ∧ least b=least x)

theorem compare (l : i≤d) (u : b%3≠0) : v i b ≤ (1/delta)*v d b := by
  rw [one_div,inv_mul_eq_div,le_div_iff₀ delta_pos,mul_comm]
  by_cases a : i=0
  · subst i
    rw [v,PeriodPath.init,v,←mul_div_assoc,mul_one]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact le_trans (half_le_self eta_pos.le) (UnitUniform.floor _ _ u)
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
  exact UnitUniform.weighted (by omega) r b

theorem group {d₀ : ℕ} (l : i≤d) (v₀ : i≤d₀) (o : b%2=1) (u : b%3≠0)
    (p : ∀ z ∈ U, z%2=1 ∧ S^[i] z=b) :
    (∑ z ∈ U, weight z d / (z:ℝ)) ≤ (1/delta)*v d₀ b := by
  apply le_trans _ ((Q3FiniteTree.tree b i U o p).trans (compare v₀ u))
  exact sum_le_sum fun z hz =>
    div_le_div_of_nonneg_right (RecordShare.monotone (p z hz).1 l) (by positivity)

theorem adaptive {d₀ : ℕ} (l : N≤M) (a : ∀ y ∈ E, exit M y)
    (t : ∀ i≤d, ∀ b<N, S^[d-i] b ∈ E → i≤d₀)
    (p : ∀ z ∈ U, z%2=1 ∧ z%3≠0 ∧ S^[d] z ∈ E ∧ minimum z<N ∧ least z=least x) :
    (∑ z ∈ U, weight z d / (z:ℝ)) ≤ (1/delta) * ∑ b ∈ exits N x, v d₀ b := by
  classical
  have q (z) (hz : z ∈ U) : ∃ i≤d, exit N (S^[i] z) ∧ S^[i] z%2=1 ∧
      S^[i] z%3≠0 ∧ least (S^[i] z)=least z := by
    obtain ⟨o,u,r,h,_⟩ := p z hz
    exact FloorTransferHit.hit l a o u r h
  choose! k e s using q
  let key := fun z => S^[k z] z
  have m : Set.MapsTo key U (exits N x) := by
    intro z hz
    obtain ⟨w,_,_,g⟩ := s z hz
    exact mem_filter.mpr ⟨mem_range.mpr w.1,w,g.trans (p z hz).2.2.2.2⟩
  rw [←sum_fiberwise_of_maps_to m,mul_sum]
  apply sum_le_sum
  intro b _
  rcases (U.filter fun z => key z=b).eq_empty_or_nonempty with f|⟨c,hc⟩
  · rw [f,sum_empty]
    exact mul_nonneg (div_nonneg zero_le_one delta_pos.le)
      (div_nonneg (StreamEdge.pos ..) (by positivity))
  obtain ⟨w,rfl⟩ := mem_filter.mp hc
  obtain ⟨h,o,u,_⟩ := s c w
  have r := t (k c) (e c w) _ h.1 (by
    rw [←Function.iterate_add_apply,Nat.sub_add_cancel (e c w)]
    exact (p c w).2.2.1)
  apply group (e c w) r o u
  intro z hz
  obtain ⟨v,g⟩ := mem_filter.mp hz
  have f := FloorTransferHit.unique a (p z v).2.2.1 (p c w).2.2.1 (e z v) (e c w) g
  exact ⟨(p z v).1,by unfold key at g; rw [f] at g; exact g⟩

theorem bound : ∃ C : ℝ, 0<C ∧ ∀ {d N M x : ℕ} {E U : Finset ℕ},
    1≤d → N≤M → (∀ y ∈ E, exit M y) →
    (∀ z ∈ U, z%2=1 ∧ z%3≠0 ∧ S^[d] z ∈ E ∧ minimum z<N ∧ least z=least x) →
    (∑ z ∈ U, weight z d / (z:ℝ)) ≤ C * ∑ b ∈ exits N x, v d b := by
  refine ⟨1/delta,div_pos zero_lt_one delta_pos,?_⟩
  intro d N M x E U _ l a p
  exact adaptive l a (fun i hi _ _ _ => hi) p

#print axioms group
#print axioms adaptive
#print axioms bound
end
end FloorTransferLow
