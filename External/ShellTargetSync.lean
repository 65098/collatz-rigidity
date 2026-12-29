import ShellTargetHigh

/-! The very same shortcut time must satisfy both deadlines.
The exceptional sources are controlled uniformly in the terminal clock. -/
namespace ShellTargetSync
open Finset Filter Topology FloorAll Q1Retention CrossScale Clock24 ShellHarmonicLow
variable {n L b : ℕ}

def low (L n b : ℕ) := ∃ t ≤ 10*b.log2+18, odds b t ≤ n ∧ run b t < 2^L

theorem sync (o : b%2=1) (p : timely L b) {i : ℕ} (l : i≤n) (w : S^[i] b < 2^L) :
    low L n b := by
  obtain ⟨t,u,r⟩ := p
  by_cases a : odds b t ≤ n
  · exact ⟨t,u,a,r⟩
  obtain ⟨d,v,m,_⟩ := Q3ShellOdd.lift b o i
  have h : d < t := by
    by_contra! h
    have z := Q3ShellOrbit.mono b t d h
    omega
  exact ⟨d,h.le.trans u,v.le.trans l,m.symm ▸ w⟩

theorem loss {ε : ℝ} (e : 0<ε) :
    ∀ᶠ L in atTop, ∀ n : ℕ, ∀ B : Finset ℕ,
      (∀ b ∈ B, b%2=1 ∧ b<2^n) → (B.image (S^[n])).card ≤ n →
      (∀ b ∈ B, ¬low L n b) → (∑ b ∈ B, (1:ℝ)/b) ≤ ε*n := by
  classical
  filter_upwards [ShellTargetHigh.uniform (half_pos e),eventually_ge_atTop 3,
    fee_limit.eventually (gt_mem_nhds (half_pos e))] with L q l a
  intro n B p m z
  rw [←sum_filter_add_sum_filter_not B (timely L),
    show ε*(n:ℝ)=ε/2*n+ε/2*n by ring]
  apply add_le_add
  · apply q n
    · intro b hb
      obtain ⟨r,t⟩ := mem_filter.mp hb
      exact ⟨(p b r).1,(p b r).2,fun i g =>
        le_of_not_gt fun w => z b r (sync (p b r).1 t g w)⟩
    · exact (card_le_card (image_subset_image (filter_subset _ _))).trans m
  apply le_trans _ (show (n:ℝ)*fee L ≤ ε/2*n by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right a.le (by positivity))
  apply late_mass l (fun b hb => p b (mem_filter.mp hb).1)
  exact fun _ hb j h => le_of_not_gt (fun v => (mem_filter.mp hb).2 ⟨j,h,v⟩)

theorem obstruction (g : ¬ ∀ x, 0<x → GateTest.Converges x) :
    ∃ ε : ℝ, 0<ε ∧ ∀ᶠ L : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∃ A : Finset ℕ,
      (∀ b ∈ A, b%2=1 ∧ b<2^n ∧ low L n b) ∧ 1 ∉ A.image (S^[n]) ∧
      (A.image (S^[n])).card ≤ n/11 ∧ ε*n < ∑ b ∈ A, 1/(b:ℝ) := by
  classical
  obtain ⟨ε,e,t⟩ := HarmonicThin.obstruction g
  refine ⟨ε/2,half_pos e,?_⟩
  filter_upwards [loss (half_pos e)] with L u
  filter_upwards [t] with n v
  obtain ⟨B,p,r,m,z⟩ := v
  have j : (B.filter (low L n)).image (S^[n]) ⊆ B.image (S^[n]) :=
    image_subset_image (filter_subset _ _)
  refine ⟨B.filter (low L n),?_,fun h => r (j h),(card_le_card j).trans m,?_⟩
  · intro b hb
    obtain ⟨a,d⟩ := mem_filter.mp hb
    exact ⟨(p b a).1,(p b a).2,d⟩
  have y := u n (B.filter (fun b => ¬low L n b))
    (fun b hb => p b (mem_filter.mp hb).1)
    ((card_le_card (image_subset_image (filter_subset _ _))).trans
      (m.trans (Nat.div_le_self n 11))) (fun _ hb => (mem_filter.mp hb).2)
  rw [←sum_filter_add_sum_filter_not B (low L n)] at z
  linarith only [z,y]

def Test (L : ℕ) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ᶠ n : ℕ in atTop, ∀ B : Finset ℕ,
    (∀ b ∈ B, b%2=1 ∧ b<2^n ∧ low L n b) → 1 ∉ B.image (S^[n]) →
    (B.image (S^[n])).card ≤ n/11 → (∑ b ∈ B, (1:ℝ)/b) ≤ ε*n

theorem cofinal :
    (∃ᶠ L : ℕ in atTop, Test L) ↔ ∀ x, 0<x → GateTest.Converges x := by
  constructor
  · intro g
    by_contra r
    obtain ⟨ε,e,v⟩ := obstruction r
    obtain ⟨L,u,t⟩ := (g.and_eventually v).exists
    obtain ⟨n,h,B,p,m,z,y⟩ := ((u ε e).and_eventually t).exists
    exact y.not_ge (h B p m z)
  intro g
  apply Eventually.frequently
  filter_upwards with L
  intro ε e
  exact ((HarmonicThin.weak_iff.mpr g) ε e).mono fun _ a B p =>
    a B (fun b hb => ⟨(p b hb).1,(p b hb).2.1⟩)

#print axioms sync
#print axioms loss
#print axioms obstruction
#print axioms cofinal
end ShellTargetSync
