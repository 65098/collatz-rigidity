import FloorTransfer

/-! Only charges with minimum in the half-open interval [N,M)
must be added to transfer from the lower threshold. -/
namespace FloorTransferBand
open Finset Filter FloorAtomTail FloorCanonical EventualFloorFlow Q1Retention CrossScale
open FloorTransferHigh (D stable)
open FloorTransferLow (exits)
open FloorTransfer (U Allows clock)
open PeriodMoment
open scoped Classical
noncomputable section
variable {N M x : ℕ} {B : Finset ℕ}

theorem labels (l : N ≤ M) (a : ∀ b ∈ B, least b = least x ∧ N ≤ b ∧ b < M) :
    ∑ b ∈ B, EventualMinimum.mass b ≤ D N x - D M x := by
  rw [EventualMinimum.finite,le_sub_iff_add_le]
  apply le_of_tendsto_of_tendsto
    ((EventualDensity.shell (EventualMinimum.stableSet B)).add
      (EventualDensity.shell (FloorTransferHigh.stable M x)))
    (EventualDensity.shell (FloorTransferHigh.stable N x))
  apply Eventually.of_forall
  intro h
  simp only [FloorLaw.freq,←add_div,←Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  rw [←card_union_of_disjoint]
  · apply card_le_card
    intro z hz
    simp only [mem_union,mem_filter] at hz ⊢
    rcases hz with ⟨p,g⟩|⟨p,r,q⟩
    · exact ⟨p,(EventualMinimum.stable z).symm.trans (a _ g).1,(a _ g).2.1⟩
    exact ⟨p,r,l.trans q⟩
  apply disjoint_left.mpr
  intro z h g
  simp only [mem_filter] at h g
  exact (a _ h.2).2.2.not_ge g.2.2

theorem high_part : ∃ C : ℕ, 0<C ∧ ∀ {d N M x : ℕ} {E U : Finset ℕ},
    N ≤ M → (∀ y ∈ E, exit M y) →
    (∀ z ∈ U, z%2=1 ∧ z%3≠0 ∧ S^[d] z ∈ E ∧ N ≤ minimum z ∧ least z=least x) →
    (∑ z ∈ U, weight z d / (z:ℝ)) ≤ (C:ℝ) * (D N x - D M x) := by
  obtain ⟨C,p,c⟩ := FloorAtomAntichain.bound
  refine ⟨C,p,?_⟩
  intro d N M x E U l a m
  apply le_trans (b:=∑ z ∈ U, 1/(z:ℝ))
  · apply sum_le_sum
    intro z hz
    apply div_le_div_of_nonneg_right _ (by positivity)
    simpa [weight] using RecordShare.monotone (m z hz).1 (Nat.zero_le d)
  apply le_trans _ (mul_le_mul_of_nonneg_left (labels (B:=U.image minimum) l (by
    intro b hb
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
    obtain ⟨o,_,t,v,s⟩ := m z hz
    obtain ⟨j,_,w⟩ := reach z (by omega) d
    exact ⟨(EventualMinimum.stable z).trans s,v,(min_le z j).trans_lt (w.trans_lt (a _ t).1)⟩))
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

theorem adaptive : ∃ C : ℝ, 0<C ∧ ∀ {N M d d₀ x : ℕ} {E : Finset ℕ},
    1 ≤ d → N ≤ M → E ⊆ exits M x → Allows N d d₀ E →
    (∑ y ∈ E, v d y) ≤ C * ((D N x - D M x) + U N d₀ x) := by
  obtain ⟨A,p,a⟩ := high_part
  have r := UnitUniform.delta_pos
  refine ⟨5*((A:ℝ)+1/UnitUniform.delta),by positivity,?_⟩
  intro N M d d₀ x E l u h t
  have e : ∀ y ∈ E, exit M y := fun y hy => (FloorTransfer.mem.mp (h hy)).1
  apply RecordTree.bound (fun y hy => (location (e y hy)).2.2.1)
  intro Z f
  rw [mul_assoc]
  apply FloorTransferHigh.convert l _ f
  intro V g
  have same (z) (hz : z ∈ V) : least z=least x :=
    (FloorRaySpeed.same (j:=d) (g z hz).1 rfl).symm.trans (FloorTransfer.mem.mp (h (g z hz).2.2)).2
  rw [←sum_filter_add_sum_filter_not V (fun z => minimum z<N)]
  have w := sub_nonneg.mpr (FloorTransfer.mono u x)
  have s := FloorTransfer.u_nonneg N d₀ x
  apply le_trans (b:=(1/UnitUniform.delta)*U N d₀ x + (A:ℝ)*(D N x - D M x))
  · apply add_le_add
    · apply FloorTransferLow.adaptive u e t
      intro z hz
      obtain ⟨q,y⟩ := mem_filter.mp hz
      exact ⟨(g z q).1,(g z q).2.1,(g z q).2.2,y,same z q⟩
    apply a u e
    intro z hz
    obtain ⟨q,y⟩ := mem_filter.mp hz
    exact ⟨(g z q).1,(g z q).2.1,(g z q).2.2,le_of_not_gt y,same z q⟩
  linarith only [show 0 ≤ (A:ℝ)*U N d₀ x by positivity,
    show 0 ≤ (1/UnitUniform.delta)*(D N x - D M x) by positivity]

theorem fixed : ∃ C : ℝ, 0<C ∧ ∀ {N M d x : ℕ},
    1 ≤ d → N ≤ M → U M d x ≤ C * (D N x - D M x + U N d x) := by
  obtain ⟨C,p,r⟩ := adaptive
  exact ⟨C,p,fun l h => r l h (Subset.refl _) (fun _ e _ _ _ => e)⟩

theorem dyadic : ∃ C : ℝ, 0<C ∧ ∀ {j k x : ℕ},
    1 ≤ j → j ≤ k →
    U (2^k) (clock k) x ≤ C * (D (2^j) x - D (2^k) x + U (2^j) (clock j) x) := by
  obtain ⟨C,p,r⟩ := adaptive
  refine ⟨C,p,?_⟩
  intro j k x l h
  apply r (by unfold clock; omega) (Nat.pow_le_pow_right (by decide) h) (Subset.refl _)
  intro i t b v w
  exact FloorTransferDepth.dyadic l h t v (FloorTransfer.mem.mp w).1


#print axioms labels
#print axioms fixed
#print axioms dyadic
end
end FloorTransferBand
