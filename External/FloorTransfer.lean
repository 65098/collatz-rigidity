import FloorTransferLow
import FloorTransferHigh
import FloorTransferDepth

/-! A single constant for any pair of nested exit thresholds. -/
namespace FloorTransfer
open Finset Filter FloorAtomTail FloorCanonical EventualFloorFlow Q1Retention CrossScale
open FloorTransferHigh (D)
open FloorTransferLow (exits)
open PeriodMoment
open scoped Classical
noncomputable section
variable {N M x z d d₀ j k : ℕ} {E : Finset ℕ}

def U (N d x : ℕ) := ∑ y ∈ exits N x, v d y
def clock (j : ℕ) := (j-1)/4+2
def κ := ScaleLog.D/2
def B (j x : ℕ) := (2:ℝ)^j*(κ*D (2^j) x+U (2^j) (clock j) x)

theorem mem : z ∈ exits N x ↔ exit N z ∧ least z=least x := by
  rw [exits,mem_filter,mem_range]
  exact ⟨fun h => h.2,fun h => ⟨h.1.1,h⟩⟩

theorem u_nonneg (N d x : ℕ) : 0 ≤ U N d x := sum_nonneg (fun _ _ => v_nonneg _ _)

theorem mono (l : N ≤ M) (x : ℕ) : D M x ≤ D N x := by
  apply le_of_tendsto_of_tendsto (EventualDensity.shell (FloorTransferHigh.stable M x))
    (EventualDensity.shell (FloorTransferHigh.stable N x))
  apply Eventually.of_forall
  intro h
  unfold FloorLaw.freq
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro y hy
  simp only [mem_filter] at hy ⊢
  exact ⟨hy.1,hy.2.1,l.trans hy.2.2⟩

def Allows (N d d₀ : ℕ) (E : Finset ℕ) :=
  ∀ i≤d, ∀ b<N, S^[d-i] b ∈ E → i≤d₀

theorem adaptive : ∃ C : ℝ, 0<C ∧ ∀ {N M d d₀ x : ℕ} {E : Finset ℕ},
    1 ≤ d → N ≤ M → E ⊆ exits M x → Allows N d d₀ E →
    (∑ y ∈ E, v d y) ≤ C * (D N x + U N d₀ x) := by
  obtain ⟨A,p,a⟩ := FloorTransferHigh.bound
  have r := UnitUniform.delta_pos
  refine ⟨5*((A:ℝ)+1/UnitUniform.delta),by positivity,?_⟩
  intro N M d d₀ x E l u h t
  have e : ∀ y ∈ E, exit M y := fun y hy => (mem.mp (h hy)).1
  apply RecordTree.bound (fun y hy => (location (e y hy)).2.2.1)
  intro Z f
  rw [mul_assoc]
  apply FloorTransferHigh.convert l _ f
  intro V g
  have same (z) (hz : z ∈ V) : least z=least x :=
    (FloorRaySpeed.same (j:=d) (g z hz).1 rfl).symm.trans (mem.mp (h (g z hz).2.2)).2
  rw [←sum_filter_add_sum_filter_not V (fun z => minimum z<N)]
  have w := FloorTransferHigh.nonneg N x
  have s := u_nonneg N d₀ x
  apply le_trans (b:=(1/UnitUniform.delta)*U N d₀ x + (A:ℝ)*D N x)
  · apply add_le_add
    · apply FloorTransferLow.adaptive u e t
      intro z hz
      obtain ⟨q,y⟩ := mem_filter.mp hz
      exact ⟨(g z q).1,(g z q).2.1,(g z q).2.2,y,same z q⟩
    apply a e
    intro z hz
    obtain ⟨q,y⟩ := mem_filter.mp hz
    exact ⟨(g z q).1,(g z q).2.1,(g z q).2.2,le_of_not_gt y,same z q⟩
  linarith only [show 0 ≤ (A:ℝ)*U N d₀ x by positivity,
    show 0 ≤ (1/UnitUniform.delta)*D N x by positivity]

theorem fixed : ∃ C : ℝ, 0<C ∧ ∀ {N M d x : ℕ},
    1 ≤ d → N ≤ M → U M d x ≤ C * (D N x + U N d x) := by
  obtain ⟨C,p,r⟩ := adaptive
  exact ⟨C,p,fun l h => r l h (Subset.refl _) (fun _ e _ _ _ => e)⟩

theorem dyadic : ∃ C : ℝ, 0<C ∧ ∀ {j k x : ℕ},
    1 ≤ j → j ≤ k →
    U (2^k) (clock k) x ≤ C * (D (2^j) x + U (2^j) (clock j) x) := by
  obtain ⟨C,p,r⟩ := adaptive
  refine ⟨C,p,?_⟩
  intro j k x l h
  apply r (by unfold clock; omega) (Nat.pow_le_pow_right (by decide) h) (Subset.refl _)
  intro i t b v w
  exact FloorTransferDepth.dyadic l h t v (mem.mp w).1

theorem kappa_pos : 0<κ := half_pos ScaleLog.pos

theorem growth : ∃ C : ℝ, 0<C ∧ ∀ {j k x : ℕ},
    1 ≤ j → j ≤ k → B k x ≤ C * 2^(k-j) * B j x := by
  obtain ⟨A,p,r⟩ := dyadic
  have q := kappa_pos
  refine ⟨1+A/κ+A,by positivity,?_⟩
  intro j k x l h
  have a := FloorTransferHigh.nonneg (2^j) x
  have u := u_nonneg (2^j) (clock j) x
  have t := mul_le_mul_of_nonneg_left (mono (Nat.pow_le_pow_right (by decide : 0<2) h) x) q.le
  unfold B
  rw [show (1+A/κ+A)*2^(k-j)*((2:ℝ)^j*(κ*D (2^j) x+U (2^j) (clock j) x)) =
      (2:ℝ)^k*((1+A/κ+A)*(κ*D (2^j) x+U (2^j) (clock j) x)) by
    rw [←mul_assoc,mul_assoc _ ((2:ℝ)^(k-j)),←pow_add,Nat.sub_add_cancel h];ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (add_le_add t (r (x:=x) l h)).trans
  rw [add_mul,add_mul,one_mul,mul_add (A/κ),←mul_assoc (A/κ),div_mul_cancel₀ _ q.ne']
  linarith only [u,show 0 ≤ A/κ*U (2^j) (clock j) x by positivity,
    show 0 ≤ A*κ*D (2^j) x by positivity]


theorem value (l : 1 ≤ j) (x : ℕ) : B j x = FloorRayTest.scaled x (2^j) := by
  have v : U (2^j) (clock j) x = ∑ y ∈ range (2^j),
      if least y = least x ∧ exit (2^j) y then StreamEdge.mass y else 0 := by
    unfold U
    apply Eq.trans (b:=∑ y ∈ exits (2^j) x, StreamEdge.mass y)
    · exact sum_congr rfl fun y hy => (FloorExitDyadic.cost l (mem.mp hy).1).symm
    rw [exits,sum_filter]
    apply sum_congr rfl
    intro y _
    simp only [and_comm]
  have t := correctedOn (G:=fun y => least y = least x)
    (fun y => by dsimp; rw [FloorLaw.stable]) (2^j)
  rw [B,v,FloorRayTest.scaled,D,EventualDensity.value,κ,t,Nat.cast_pow,Nat.cast_ofNat]
  have w := ScaleLog.pos
  congr 1
  field_simp
  ring_nf

theorem scaled : ∃ C : ℝ, 0<C ∧ ∀ {j k x : ℕ},
    1 ≤ j → j ≤ k → FloorRayTest.scaled x (2^k) ≤ C * 2^(k-j) * FloorRayTest.scaled x (2^j) := by
  obtain ⟨C,p,v⟩ := growth
  refine ⟨C,p,?_⟩
  intro j k x l h
  rw [←value (l.trans h),←value l]
  exact v l h

#print axioms value
#print axioms scaled

#print axioms fixed
#print axioms dyadic
#print axioms growth
end
end FloorTransfer
