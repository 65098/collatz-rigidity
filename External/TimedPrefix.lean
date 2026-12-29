import TimedReverse
namespace TimedPrefix
open Finset Classical CrossScale GateTest Filter Topology TimedClock TimedMinimum
noncomputable section

def initial (P : ℕ → Prop) (N : ℕ) := (Ico 1 N).filter P
def row (P : ℕ → Prop) (M : ℕ) := (Ico M (2*M)).filter P
def sparse (P : ℕ → Prop) := Tendsto (fun N => ((initial P N).card:ℝ)/N) atTop (𝓝 0)

theorem cut (P : ℕ → Prop) (N : ℕ) :
    (initial P N).card ≤ (initial P ((N+1)/2)).card + (row P ((N+1)/2)).card := by
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  intro x h
  obtain ⟨a,e⟩ := mem_filter.mp h
  have := mem_Ico.mp a
  by_cases q : x < (N+1)/2
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨this.1,q⟩,e⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,e⟩)

theorem bound {P : ℕ → Prop} {c L : ℕ} (h : ∀ M ≥ L, 2*c*(row P M).card < M) (N : ℕ) :
    c*(initial P N).card ≤ N+c*(2*L+2) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases e : N ≤ 2*L+2
    · have g : (initial P N).card ≤ 2*L+2 := by
        apply (card_le_card (filter_subset ..)).trans
        rw [Nat.card_Ico];omega
      exact (Nat.mul_le_mul_left c g).trans (Nat.le_add_left ..)
    let M := (N+1)/2
    have u := ih M (by unfold M;omega)
    have v := h M (by unfold M;omega)
    have g : c*(initial P N).card ≤ c*(initial P M).card + c*(row P M).card := by
      rw [←mul_add]
      exact Nat.mul_le_mul_left _ (cut ..)
    rw [mul_assoc] at v
    unfold M at *
    omega

theorem lift {P : ℕ → Prop} (h : ∀ c : ℕ, ∀ᶠ M in atTop, c*(row P M).card < M) : sparse P := by
  apply TimedMinimum.decay (F:=fun N => (initial P N).card)
  intro c
  obtain ⟨L,g⟩ := eventually_atTop.1 (h (2*(2*c)))
  filter_upwards [eventually_gt_atTop (2*c*(2*L+2))] with N u
  have w := bound g N
  rw [mul_assoc 2 c (initial P N).card] at w
  omega

theorem monotone {M x : ℕ} (p : 0<M) (u : M ≤ x) : limit M ≤ limit x := by
  have q := (Nat.le_log2 (p.trans_le u).ne').mpr ((Nat.log2_self_le p.ne').trans u)
  unfold limit bits
  omega

theorem minimum : sparse (fun x => ¬settled x (limit x)) := by
  apply lift
  intro c
  filter_upwards [small c,eventually_gt_atTop 0] with M h p
  apply lt_of_le_of_lt _ h
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x a
  have get {P : ℕ → Prop} (w : x ∈ row P M) : x ∈ Ico M (2*M) ∧ P x := mem_filter.mp w
  obtain ⟨u,e⟩ := get a
  refine mem_filter.mpr ⟨u,?_⟩
  rintro ⟨i,b,g⟩
  exact e ⟨i,b.trans (monotone p (mem_Ico.mp u).1),g⟩

theorem subset {P Q : ℕ → Prop} (h : sparse P) (g : ∀ x, 0<x → Q x → P x) : sparse Q := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
  · intro N;positivity
  intro N
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x a
  obtain ⟨u,e⟩ := mem_filter.mp a
  exact mem_filter.mpr ⟨u,g x (mem_Ico.mp u).1 e⟩

theorem late : sparse (fun x => Converges x ∧ ∀ i ≤ limit x, run x i ≠ 1) := by
  apply subset minimum
  rintro x p ⟨⟨j,v⟩,g⟩ ⟨i,u,w⟩
  have d := w j
  have e := GateTest.pos x i p
  exact g i u (by omega)
#print axioms late
end
end TimedPrefix
