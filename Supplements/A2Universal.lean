import ClockSeparation

namespace UniversalClock
open Finset Filter Classical GuardRunStack ClockProfile ClockSeparation PrimitiveRoots WordCover

theorem diagonal (f : ℕ → ℕ → ℕ → ℕ) (p : ∀ a b, Tendsto (f a b) atTop atTop) :
    ∃ g : ℕ → ℕ, Tendsto g atTop atTop ∧ ∀ a b, ∀ᶠ h in atTop, g h ≤ f a b h := by
  let pred := fun h n : ℕ =>
    ∀ a ∈ range (n+1), ∀ b ∈ range (n+1), n ≤ f a b h
  let S := fun h : ℕ => (range (h+1)).filter (pred h)
  have q (h : ℕ) : (S h).Nonempty := ⟨0,mem_filter.mpr
    ⟨mem_range.mpr (by omega),fun _ _ _ _ => Nat.zero_le _⟩⟩
  let g := fun h => (S h).max' (q h)
  have u : Tendsto g atTop atTop := by
    apply tendsto_atTop.2
    intro n
    have l : ∀ᶠ h in atTop, ∀ a ∈ range (n+1), ∀ b ∈ range (n+1), n ≤ f a b h := by
      rw [eventually_all_finset]
      intro a _
      rw [eventually_all_finset]
      exact fun b _ => (p a b).eventually (eventually_ge_atTop n)
    filter_upwards [eventually_ge_atTop n,l] with h i j
    exact le_max' (S h) n (mem_filter.mpr ⟨mem_range.mpr (by omega),j⟩)
  refine ⟨g,u,fun a b => ?_⟩
  filter_upwards [u.eventually (eventually_ge_atTop a),u.eventually (eventually_ge_atTop b)] with h x y
  have m : g h ∈ S h := max'_mem (S h) (q h)
  exact (mem_filter.mp m).2 a (mem_range.mpr (by omega)) b (mem_range.mpr (by omega))

theorem larger {P Q : ℕ → ℕ → Prop} (v : ∀ᶠ h in atTop, ∀ t, P h t → Q h t)
    (m : ¬Summable (rate P)) : ¬Summable (rate Q) := by
  obtain ⟨N,r⟩ := eventually_atTop.mp v
  intro u
  apply m
  apply (summable_nat_add_iff N).mp
  apply Summable.of_nonneg_of_le (fun i => by unfold rate;positivity) _ ((summable_nat_add_iff N).mpr u)
  intro i
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  unfold tally
  apply HubVariance.mono
  intro t _
  by_cases x : P (i+N) t
  · simp [bit,x,r _ (Nat.le_add_left _ _) _ x]
  · simp [bit,x]

def Works (a b : ℕ) (C : ℕ → ℕ) :=
  ∀ (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ), (∀ h, M h ≤ 2^(h/4)) →
    ¬Summable (rate (spaced (control a b M Z C))) ∧
    ((∃ x, 0 < x ∧ ¬GateTest.Converges x) → ¬Summable (rate (spaced (profile a b M Z C))))

theorem simultaneous : ∃ C : ℕ → ℕ, Tendsto C atTop atTop ∧ ∀ a b, 4*b < a → Works a b C := by
  have existsEach (a b : ℕ) : ∃ f, Tendsto f atTop atTop ∧ (4*b < a → Works a b f) := by
    by_cases l : 4*b < a
    · obtain ⟨f,u,v⟩ := ClockSeparation.both l
      exact ⟨f,u,fun _ => v⟩
    exact ⟨id,tendsto_id,fun q => (l q).elim⟩
  choose f p q using existsEach
  obtain ⟨g,t,v⟩ := diagonal f p
  refine ⟨g,t,?_⟩
  intro a b l M Z room
  obtain ⟨u,w⟩ := q a b l M Z room
  constructor
  · apply larger _ u
    filter_upwards [v a b] with h j
    exact fun _ z => ⟨⟨z.1.1,lt_of_le_of_lt (Nat.mul_le_mul_right _ j) z.1.2⟩,z.2⟩
  intro bad
  apply larger _ (w bad)
  filter_upwards [v a b] with h j
  exact fun _ z => ⟨⟨z.1.1,lt_of_le_of_lt (Nat.mul_le_mul_right _ j) z.1.2⟩,z.2⟩
#print axioms diagonal
#print axioms larger
#print axioms simultaneous
end UniversalClock
