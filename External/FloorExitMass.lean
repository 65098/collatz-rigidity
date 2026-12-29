import FloorExitFiber
import EventualFloorFlow
import FloorAtomAntichain
import RecordTree
import RecordShare

/-! Bound an entire row of weighted exit predecessors by the density of
their possible minimum labels. Translating nonunits costs only a factor five. -/
namespace FloorExitMass
open Finset CrossScale Q1Retention FloorAtomTail EventualFloorFlow PeriodMoment
variable {N d z C : ℕ} {B E : Finset ℕ}

def move (z : ℕ) := 4*z+1

theorem transfer (o : z%2=1) (l : 1≤d) : S^[d] (move z)=S^[d] z := by
  have e : T (move z)=2*(2*T z) := by unfold move T; split_ifs <;> omega
  have q : S (move z)=S z := by rw [S,e,ev,ev];rfl
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Nat.add_comm,Function.iterate_succ_apply,Function.iterate_succ_apply,q]

theorem pay (o : ∀ z ∈ B, z%2=1) :
    (∑ z ∈ B, 1/(z:ℝ)) ≤ 5 * ∑ z ∈ B.image move, 1/(z:ℝ) := by
  rw [sum_image (by intro x _ y _ h; unfold move at h;omega), mul_sum]
  apply sum_le_sum
  intro z hz
  have p := o z hz
  have u : 0 < (z:ℝ) := by exact_mod_cast (show 0<z by omega)
  have v : 0 < (move z:ℝ) := by exact_mod_cast (show 0<move z by unfold move; omega)
  rw [mul_one_div,div_le_div_iff₀ u v,one_mul]
  exact_mod_cast (show move z≤5*z by unfold move; omega)

theorem convert (l : 1≤d) {K : ℝ}
    (g : ∀ U : Finset ℕ, (∀ z ∈ U, z%2=1 ∧ z%3≠0 ∧ S^[d] z ∈ E) →
      (∑ z ∈ U, 1/(z:ℝ)) ≤ K)
    (a : ∀ z ∈ B, z%2=1 ∧ S^[d] z ∈ E) :
    (∑ z ∈ B, weight z d / (z:ℝ)) ≤ 6*K := by
  apply le_trans (b:=∑ z ∈ B, 1/(z:ℝ))
  · apply sum_le_sum
    intro z hz
    apply div_le_div_of_nonneg_right _ (by positivity)
    simpa [weight] using RecordShare.monotone (a z hz).1 (Nat.zero_le d)
  rw [←sum_filter_add_sum_filter_not B (fun z => z%3≠0),show 6*K=K+5*K by ring]
  apply add_le_add
  · apply g
    intro z hz
    obtain ⟨w,t⟩ := mem_filter.mp hz
    exact ⟨(a z w).1,t,(a z w).2⟩
  apply (pay (fun z hz => (a z (mem_filter.mp hz).1).1)).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply g
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨w,t⟩ := mem_filter.mp hx
  rw [transfer (a x w).1 l]
  exact ⟨by unfold move;omega,by unfold move;omega,(a x w).2⟩

theorem bound : ∃ C : ℕ, 0<C ∧ ∀ {N d : ℕ} {E : Finset ℕ}, 1≤d →
    (∀ y ∈ E, exit N y) → (∑ y ∈ E, v d y) ≤
      (C:ℝ) * ∑ b ∈ FloorExitFiber.F N d E, EventualMinimum.mass b := by
  obtain ⟨C,p,c⟩ := FloorAtomAntichain.bound
  refine ⟨6*C,by positivity,?_⟩
  intro N d E l a
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  apply RecordTree.bound (fun y hy => (location (a y hy)).2.2.1)
  intro B q
  apply convert l _ q
  intro U m
  have t : Set.MapsTo minimum U (FloorExitFiber.F N d E) := by
    intro z hz
    obtain ⟨o,u,r⟩ := m z hz
    exact FloorExitFiber.cover a o u r
  rw [←sum_fiberwise_of_maps_to t,mul_sum]
  apply sum_le_sum
  intro b _
  apply c
  · intro z hz
    obtain ⟨w,e⟩ := mem_filter.mp hz
    exact ⟨(m z w).1,(m z w).2.1,e⟩
  intro z hz k hk
  by_cases f : k=0
  · subst k; rfl
  exact False.elim (FloorExitFiber.separate a (m z (mem_filter.mp hz).1).2.2
    (by omega : 0<k) (m _ (mem_filter.mp hk).1).2.2)

#print axioms transfer
#print axioms convert
#print axioms bound
end FloorExitMass
