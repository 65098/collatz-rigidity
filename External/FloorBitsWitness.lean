import FloorBitsTail

/-! A single-scale witness uniformly in the certification horizon. -/
namespace FloorBitsTail
open Finset FloorBits FloorClock Filter GateTest

theorem witness (n : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ A C : ℕ, 0<A ∧ 0<C ∧ ∀ᶠ h : ℕ in atTop, ∀ D ≥ limit h,
      ∃ r ∈ Ico (h/A) h, 1 ≤ (C:ℝ)*((r:ℝ)+1)*B (misses h D) h r := by
  obtain ⟨a,c,p,q,t⟩ := obstruction n
  refine ⟨a,a*c,p,Nat.mul_pos p q,?_⟩
  filter_upwards [t,eventually_gt_atTop 0] with h e u
  intro D d
  let F := B (misses h D) h
  have l : h/a < h := by
    refine lt_of_le_of_ne (Nat.div_le_self h a) ?_
    intro g
    have w := e D d
    rw [g,Ico_self,sum_empty] at w
    exact (show (0:ℝ)<1/c by positivity).not_ge w
  by_contra! v
  have b (r : ℕ) (m : r ∈ Ico (h/a) h) : F r < 1/((c:ℝ)*h) := by
    have w := (Nat.div_lt_iff_lt_mul p).mp (Nat.lt_succ_of_le (mem_Ico.mp m).1)
    have z : (h:ℝ) ≤ (r+1 : ℝ)*a := by exact_mod_cast w.le
    rw [lt_div_iff₀ (by positivity),mul_comm]
    apply lt_of_le_of_lt _ (v r m)
    have j : 0 ≤ F r := by unfold F B; positivity
    apply mul_le_mul_of_nonneg_right _ j
    rw [Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) c)]
  have y := (e D d).trans_lt (sum_lt_sum_of_nonempty (nonempty_Ico.mpr l) b)
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico] at y
  apply y.not_ge
  apply le_trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.sub_le h (h/a)) : ((h-h/a:ℕ):ℝ) ≤ h) (by positivity))
  exact le_of_eq (by field_simp)

theorem oneLevel :
    (∀ A C : ℕ, 0<A → 0<C → ∀ K : ℕ, ∃ h ≥ K, ∃ D ≥ limit h,
      ∀ r ∈ Ico (h/A) h, (C:ℝ)*((r:ℝ)+1)*B (misses h D) h r < 1) ↔
      ∀ x, 0<x → Converges x := by
  constructor
  · intro t x p
    by_contra u
    obtain ⟨a,c,q,d,w⟩ := witness ⟨x,p,u⟩
    obtain ⟨k,l⟩ := eventually_atTop.mp w
    obtain ⟨h,e,D,f,s⟩ := t a c q d k
    obtain ⟨r,m,v⟩ := l h e D f
    exact (s r m).not_ge v
  intro g a c _ _ k
  have t : ∀ b ∈ Q3ShellCount.box k, ∃ i, CrossScale.run b i=1 := by
    intro b hb
    exact g b ((Nat.two_pow_pos k).trans_le (mem_Ico.mp hb).1)
  choose! f p using t
  let D := limit k + (Q3ShellCount.box k).sup f
  have z : misses k D = ∅ := by
    apply eq_empty_of_forall_notMem
    intro b hb
    obtain ⟨e,n⟩ := mem_filter.mp hb
    have j : f b ≤ D := (le_sup (f:=f) e).trans (Nat.le_add_left _ _)
    exact n (mem_image.mpr ⟨f b,mem_range.mpr (Nat.lt_succ_of_le j),p b e⟩)
  exact ⟨k,le_rfl,D,Nat.le_add_right _ _,fun r _ => by simp [z,B,avg,col]⟩

#print axioms witness
#print axioms oneLevel
end FloorBitsTail
