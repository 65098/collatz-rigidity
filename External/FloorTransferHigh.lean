import FloorExitMass
import FloorRaySpeed
import EventualDistribution

/-! Density bound for the high part of the fixed-depth exit transfer.
Odd nonunits are translated with their exact multiplicative weight. -/
namespace FloorTransferHigh
open Finset Filter Topology FloorAtomTail FloorCanonical EventualFloorFlow Q1Retention CrossScale
open FloorExitMass (move)
noncomputable section
variable {N M x z d : ℕ} {E B : Finset ℕ}

def D (N x : ℕ) := EventualDensity.value (fun z => least z = least x ∧ high N z)

theorem stable (N x : ℕ) : ∀ᶠ z in atTop,
    (least (T z) = least x ∧ high N (T z)) ↔ (least z = least x ∧ high N z) := by
  filter_upwards [EventualFloorFlow.stable N] with z h
  rw [FloorLaw.stable,h]

theorem nonneg (N x : ℕ) : 0 ≤ D N x :=
  ge_of_tendsto (EventualDensity.shell (stable N x))
    (Eventually.of_forall (fun _ => by unfold FloorLaw.freq; positivity))

theorem labels (a : ∀ b ∈ B, least b = least x ∧ N ≤ b) :
    ∑ b ∈ B, EventualMinimum.mass b ≤ D N x := by
  rw [EventualMinimum.finite]
  apply le_of_tendsto_of_tendsto (EventualDensity.shell (EventualMinimum.stableSet B))
    (EventualDensity.shell (stable N x))
  apply Eventually.of_forall
  intro h
  unfold FloorLaw.freq
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro z hz
  simp only [mem_filter] at hz ⊢
  exact ⟨hz.1,(EventualMinimum.stable z).symm.trans (a _ hz.2).1,(a _ hz.2).2⟩

theorem translate (o : z%2=1) (l : 1≤d) :
    weight z d / (z:ℝ) = 4 * (weight (move z) d / (move z:ℝ)) := by
  induction d, l using Nat.le_induction with
  | base =>
    have p : 0 < (z:ℝ) := by exact_mod_cast (show 0<z by omega)
    simp [weight,w,move]
    field_simp
    ring
  | succ n a ih =>
    rw [weight,weight,prod_range_succ,prod_range_succ,FloorExitMass.transfer o a]
    unfold weight at ih
    linear_combination w (S^[n] z) * ih

theorem convert (l : 1≤d) {K : ℝ}
    (g : ∀ U : Finset ℕ, (∀ z ∈ U, z%2=1 ∧ z%3≠0 ∧ S^[d] z ∈ E) →
      (∑ z ∈ U, weight z d /(z:ℝ)) ≤ K)
    (a : ∀ z ∈ B, z%2=1 ∧ S^[d] z ∈ E) :
    (∑ z ∈ B, weight z d / (z:ℝ)) ≤ 5*K := by
  rw [←sum_filter_add_sum_filter_not B (fun z => z%3≠0),show 5*K=K+4*K by ring]
  apply add_le_add
  · apply g
    intro z hz
    obtain ⟨w,t⟩ := mem_filter.mp hz
    exact ⟨(a z w).1,t,(a z w).2⟩
  let F := B.filter (fun z => ¬z%3≠0)
  apply le_trans _ (mul_le_mul_of_nonneg_left (g (F.image move) (by
    intro z hz
    obtain ⟨z,hf,rfl⟩ := mem_image.mp hz
    obtain ⟨w,t⟩ := mem_filter.mp hf
    rw [FloorExitMass.transfer (a z w).1 l]
    exact ⟨by unfold move;omega,by unfold move;omega,(a z w).2⟩)) (by norm_num : (0:ℝ) ≤ 4))
  rw [sum_image (by intro i _ j _ h; unfold move at h;omega),mul_sum]
  exact le_of_eq (sum_congr rfl (fun z hz => translate (a z (mem_filter.mp hz).1).1 l))

theorem bound : ∃ C : ℕ, 0<C ∧ ∀ {d N M x : ℕ} {E U : Finset ℕ},
    (∀ y ∈ E, exit M y) →
    (∀ z ∈ U, z%2=1 ∧ z%3≠0 ∧ S^[d] z ∈ E ∧ N ≤ minimum z ∧ least z=least x) →
    (∑ z ∈ U, weight z d / (z:ℝ)) ≤ (C:ℝ) * D N x := by
  obtain ⟨C,p,c⟩ := FloorAtomAntichain.bound
  refine ⟨C,p,?_⟩
  intro d N M x E U a m
  apply le_trans (b:=∑ z ∈ U, 1/(z:ℝ))
  · apply sum_le_sum
    intro z hz
    apply div_le_div_of_nonneg_right _ (by positivity)
    simpa [weight] using RecordShare.monotone (m z hz).1 (Nat.zero_le d)
  apply le_trans _ (mul_le_mul_of_nonneg_left (labels (B:=U.image minimum) (by
    intro b hb
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
    exact ⟨(EventualMinimum.stable z).trans (m z hz).2.2.2.2,(m z hz).2.2.2.1⟩))
      (Nat.cast_nonneg C))
  have t : Set.MapsTo minimum U (U.image minimum) := fun _ hz => mem_image_of_mem _ hz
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
  exact False.elim (FloorExitFiber.separate a (m z (mem_filter.mp hz).1).2.2.1
    (by omega : 0<k) (m _ (mem_filter.mp hk).1).2.2.1)

#print axioms labels
#print axioms translate
#print axioms convert
#print axioms bound
end
end FloorTransferHigh

