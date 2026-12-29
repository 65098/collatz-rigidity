import ScaleEntry
namespace ScaleSparse
open Finset Classical CrossScale ScaleAtom ScalePeak ScaleEntry GateTest Filter Topology
noncomputable section
variable {A : Finset ℕ} {M H m : ℕ}

theorem entryBound (u : atom (2*M) A) (l : ∀ y ∈ A, H<y)
    (w : StreamWindow.Window M H m) :
    ((ScaleAtom.top M A).card:ℝ)/M ≤ StreamLimit.fare m + StreamLimit.factor m/H := by
  obtain ⟨Z,s,c,r⟩ := ScaleEntry.unique u l
  have g : ScaleAtom.top M A ⊆ StreamWindow.block (StreamLanding.through H Z) M := by
    intro x a
    obtain ⟨p,q⟩ := mem_inter.mp a
    exact mem_filter.mpr ⟨q,r _ p⟩
  apply (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card g)) (by positivity)).trans
  apply (StreamLanding.full w s).trans
  apply add_le_add le_rfl
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_of_le_one_right (by unfold StreamLimit.factor;positivity) (by exact_mod_cast c)

theorem uniform (g : ∀ x, 0<x → Converges x) (c : ℕ) :
    ∀ᶠ M in atTop, c*peak M ≤ M := by
  obtain ⟨m,D,p,_,u⟩ := StreamLanding.uniform (1/((c:ℝ)+1)) (by positivity)
  let H := D+2^(4*m+5)
  have r : Tendsto (fun M : ℕ => 2*M) atTop atTop := ScaleStable.grow (by decide)
  filter_upwards [r.eventually (outside g H),eventually_ge_atTop (2^(5000*m+H))] with M a b
  have y := (Nat.two_pow_pos _).trans_le b
  have d := (Nat.le_log2 y.ne').mpr b
  have w : StreamWindow.Window M H m :=
    ⟨y,p,(Nat.le_add_right ..).trans d,Nat.le_add_left .. ,Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))⟩
  apply peakBound
  intro B t
  obtain ⟨Z,s,q,v⟩ := ScaleEntry.unique t (a B t.1)
  have o : D*Z.card ≤ H := (Nat.mul_le_mul_left D q).trans (by rw [mul_one];exact Nat.le_add_right ..)
  have h := StreamScale.scaled y (u M H w Z s o)
  have e : ScaleAtom.top M B ⊆ StreamWindow.block (StreamLanding.through H Z) M := by
    intro x z
    obtain ⟨i,j⟩ := mem_inter.mp z
    exact mem_filter.mpr ⟨j,v _ i⟩
  exact (Nat.mul_le_mul (Nat.le_succ c) (card_le_card e)).trans h.le

theorem emptyLimit (g : ∀ x, 0<x → Converges x) : Tendsto rate atTop (𝓝 0) := by
  apply TimedMinimum.decay (F:=peak)
  intro c
  filter_upwards [uniform g (c+1),eventually_gt_atTop 0] with M h p
  rw [Nat.succ_mul] at h
  by_cases e : peak M = 0
  · simpa [e] using p
  omega

theorem criterion : (∀ c L : ℕ, ∃ M > L, c*peak M < M) ↔ ∀ x, 0<x → Converges x := by
  constructor
  · intro h x p
    by_contra a
    obtain ⟨δ,y,q⟩ := forced ⟨x,p,a⟩
    obtain ⟨c,b⟩ := exists_nat_gt (1/δ)
    obtain ⟨L,g⟩ := eventually_atTop.1 q
    obtain ⟨M,l,u⟩ := h c L
    have f : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
    have v := g M l.le
    rw [rate,le_div_iff₀ f] at v
    rw [div_lt_iff₀ y] at b
    have t : (c:ℝ)*peak M < M := by exact_mod_cast u
    linarith only [t,mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α:=ℝ) c),
      mul_lt_mul_of_pos_right b f]
  intro h c L
  obtain ⟨M,r,u⟩ := ((eventually_gt_atTop L).and (uniform h (c+1))).exists
  refine ⟨M,r,?_⟩
  rw [Nat.succ_mul] at u
  by_cases e : peak M = 0
  · rw [e,mul_zero];omega
  omega
#print axioms criterion
end
end ScaleSparse
