import GuardRunEscape
namespace UniformTriple
open GuardRunEscape GuardRunIsland GuardRunPack OrbitBirth
theorem actual (M : ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (h t : ℕ) :
    keep M Z h t ↔ 2^h≤t ∧ Island t ∧
      ∀ d≤2, ∀ j<M h, ∀ r≤Nat.sqrt ((h+1)/128), ∀ i, ¬GuardRunBoundary.Path r (2*t+d) (Z h j) i := by
  have p := Nat.two_pow_pos h
  constructor
  · rintro ⟨⟨⟨⟨a,b⟩,x⟩,y⟩,z⟩
    refine ⟨a,b,?_⟩
    intro d l
    interval_cases d
    · rw [show 2*t+0=2*t-1+1 by omega];exact x
    · exact y
    · exact z
  rintro ⟨a,b,w⟩
  refine ⟨⟨⟨⟨a,b⟩,?_⟩,w 1 (by decide)⟩,w 2 (by decide)⟩
  unfold free Avoid
  rw [show 2*t-1+1=2*t+0 by omega]
  exact w 0 (by decide)
#print axioms actual
end UniformTriple
