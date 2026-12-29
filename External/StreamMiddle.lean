import StreamScale
namespace StreamMiddle
open Finset Classical GateTest TimedClock RapidWeights LoadSum Filter Topology
noncomputable section
variable {M H J D : ℕ}

def thick (M H D : ℕ) := (targets H).filter fun z => D*M ≤ (cell M H z).card*H
def keep (M H J D : ℕ) := (resistant M H J).filter fun z =>
  M ≤ D*((cell M H z).card*H) ∧ (cell M H z).card*H < D*M

theorem few (w : LoadFiber.Window M H) (D : ℕ) : D*(thick M H D).card ≤ H := by
  let Z := thick M H D
  have h : ∑ _z ∈ Z, D*M ≤ weight M H Z * H := by
    unfold weight
    rw [sum_mul]
    exact sum_le_sum fun _ e => (mem_filter.mp e).2
  rw [sum_const,smul_eq_mul] at h
  have s : Z ⊆ targets H := filter_subset ..
  have b : weight M H Z ≤ M := (sum_le_sum_of_subset s).trans
    (RapidWeights.mass w.lo (LoadFiber.ceiling w)).1
  apply Nat.le_of_mul_le_mul_right _ w.pos
  change D*Z.card*M ≤ _
  linarith only [h,Nat.mul_le_mul_right H b]

theorem cover (M H J D : ℕ) :
    load M H J ≤ weight M H (LoadMiddle.light M H J D) + weight M H (thick M H D) +
      weight M H (keep M H J D) := by
  unfold load weight
  rw [←total,←total,←total,←total]
  apply le_trans _ ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  apply card_le_card
  intro x a
  obtain ⟨z,h,r⟩ := mem_biUnion.mp a
  by_cases u : D*((cell M H z).card*H) < M
  · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨z,mem_filter.mpr ⟨h,u⟩,r⟩))
  by_cases v : D*M ≤ (cell M H z).card*H
  · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
      ⟨z,mem_filter.mpr ⟨(mem_filter.mp h).1,v⟩,r⟩))
  exact mem_union_right _ (mem_biUnion.mpr ⟨z,mem_filter.mpr ⟨h,le_of_not_gt u,lt_of_not_ge v⟩,r⟩)

theorem force {c B : ℕ} (w : LoadFiber.Window M H) (p : M ≤ c*load M H J)
    (a : B ≤ D) (l : 4*c ≤ D) (g : ∀ Z ⊆ targets H, B*Z.card ≤ H → 4*c*weight M H Z < M) :
    M ≤ D*weight M H (keep M H J D) ∧ H < D*(keep M H J D).card := by
  have h := g (thick M H D) (filter_subset ..) ((Nat.mul_le_mul_right _ a).trans (few w D))
  have q := (Nat.mul_le_mul_right _ l).trans (LoadMiddle.tiny w J D)
  have u : M ≤ 4*c*weight M H (keep M H J D) := by
    linarith only [h,q,p,Nat.mul_le_mul_left (4*c) (cover M H J D)]
  refine ⟨u.trans (Nat.mul_le_mul_right _ l),lt_of_not_ge fun e => ?_⟩
  have s : keep M H J D ⊆ targets H := fun _ t => (mem_filter.mp (mem_filter.mp t).1).1
  exact u.not_gt (g _ s ((Nat.mul_le_mul_right _ a).trans e))

theorem necessary (h : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ D L : ℕ, 0<D ∧ ∀ M ≥ L, ∀ H, (bits M)^12 ≤ H → H ≤ 2^RapidCut.bottom (bits M) →
      ∀ J, M ≤ D*weight M H (keep M H J D) ∧ H < D*(keep M H J D).card := by
  obtain ⟨c,K,r,g⟩ := RapidGoal.necessary h
  obtain ⟨B,_,f⟩ := StreamScale.small (4*c)
  obtain ⟨A,v⟩ := eventually_atTop.1 f
  obtain ⟨U,u⟩ := eventually_atTop.1 (RapidLimit.large.eventually (eventually_ge_atTop (2^60)))
  refine ⟨4*c+B,K+A+U+1,by omega,?_⟩
  intro M m H l a J
  have w : LoadFiber.Window M H := ⟨by omega,u M (by omega),l,a⟩
  exact force w (g M (by omega) H l (LoadFiber.ceiling w) J) (by omega) (by omega) (v M (by omega) H l a)

theorem stable (M H : ℕ) : ∃ J, ∀ z ∈ resistant M H J, ¬Converges z := by
  have a : ∀ z, ∃ i, Converges z → CrossScale.run z i = 1 := by
    intro z
    by_cases h : Converges z
    · obtain ⟨i,e⟩ := h
      exact ⟨i,fun _ => e⟩
    exact ⟨0,fun p => (h p).elim⟩
  choose f hf using a
  let J := (targets H).sup f
  refine ⟨J,?_⟩
  intro z v h
  obtain ⟨y,e⟩ := mem_filter.mp v
  have u : f z ≤ J := le_sup (f:=f) y
  exact e ⟨f z,by omega,by rw [hf z h];decide⟩

theorem actual (h : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ D L : ℕ, 0<D ∧ ∀ M ≥ L, ∀ H, (bits M)^12 ≤ H → H ≤ 2^RapidCut.bottom (bits M) →
      ∃ J, H < D*(keep M H J D).card ∧ ∀ z ∈ keep M H J D, 0<z ∧ ¬Converges z := by
  obtain ⟨D,L,p,f⟩ := necessary h
  refine ⟨D,L,p,?_⟩
  intro M u H l r
  obtain ⟨J,e⟩ := stable M H
  refine ⟨J,(f M u H l r J).2,?_⟩
  intro z v
  have s := (mem_filter.mp v).1
  have y := (mem_Icc.mp (mem_filter.mp s).1).1
  have q : 0 < H := (pow_pos (by unfold bits;omega : 0<bits M) _).trans_le l
  exact ⟨by omega,e z s⟩
#print axioms actual
end
end StreamMiddle
