import FluxGoal
namespace FluxCertificate
open Finset Classical NearLanding NearSites FluxSites FluxHeight HeightGain
noncomputable section
variable {n k H J b D C : ℕ}

/-- One list per shell. Only the safe-height check changes with H. -/
def left (n k H b D C : ℕ) :=
  (selected n k 0 b D C).filter fun z => ¬Safe H z

theorem antitone (p : H ≤ J) : left n k J b D C ⊆ left n k H b D C := by
  intro z a
  obtain ⟨q,g⟩ := mem_filter.mp a
  exact mem_filter.mpr ⟨q,fun h => g (monoHeight p h)⟩

theorem subLeft (n k H b D C : ℕ) :
    residual n k b D C ⊆ left n k H b D C := by
  intro z a
  obtain ⟨q,g⟩ := mem_filter.mp a
  refine mem_filter.mpr ⟨q,?_⟩
  rintro ⟨t,h,_⟩
  exact g ⟨t,h⟩

theorem finish (n k b D C : ℕ) :
    ∃ H ≥ 2, ∀ J ≥ H, left n k J b D C = residual n k b D C := by
  obtain ⟨H,p,g⟩ := finiteHeight (2^b)
  refine ⟨H,p,fun J u => Subset.antisymm ?_ (subLeft ..)⟩
  intro z Z
  obtain ⟨A,v⟩ := mem_filter.mp Z
  have r := (mem_Icc.mp (mem_filter.mp (sub _ _ _ _ _ _ A)).1).2
  exact mem_filter.mpr ⟨A,fun h => v (monoHeight u (g _ r h))⟩

/-- Any finite covering of the list by safe points and a remainder
    suffices, with no need for a common height in the hypotheses. -/
theorem charge {U : Finset ℕ}
    (h : ∀ z ∈ selected n k 0 b D C, z ∉ U → ∃ H, Safe H z) :
    ∃ H ≥ 2, ∀ J ≥ H, (left n k J b D C).card ≤ U.card := by
  obtain ⟨H,p,g⟩ := finish n k b D C
  refine ⟨H,p,?_⟩
  intro J j
  rw [g J j]
  apply card_le_card
  intro z Z
  obtain ⟨a,e⟩ := mem_filter.mp Z
  by_contra u
  obtain ⟨_,t,f,_⟩ := h z a u
  exact e ⟨t,f⟩

def Bound := ∀ D C L : ℕ, ∃ n k : ℕ, L < k ∧ k*k+k ≤ n ∧
  ∃ b ∈ cuts n k, ∃ H ≥ 2, 4*C*(left n k H b D C).card < 2^b

theorem compare : Bound ↔ FluxGoal.Bound := by
  rw [FluxGoal.exactTest]
  constructor
  · intro p D C L
    obtain ⟨n,k,a,e,b,B,H,_,w⟩ := p D C L
    exact ⟨n,k,a,e,b,B,(Nat.mul_le_mul_left _ (card_le_card (subLeft ..))).trans_lt w⟩
  intro p D C L
  obtain ⟨n,k,a,e,b,B,w⟩ := p D C L
  obtain ⟨H,h,g⟩ := finish n k b D C
  exact ⟨n,k,a,e,b,B,H,h,by rw [g H le_rfl];exact w⟩

theorem criterion : Bound ↔ ∀ x, 0 < x → GateTest.Converges x :=
  compare.trans FluxGoal.equivalence

theorem lower (bad : ∃ x, 0 < x ∧ ¬GateTest.Converges x) :
    ∃ D C L : ℕ, ∀ n k : ℕ, L < k → k*k+k ≤ n → ∀ H, ∀ b ∈ cuts n k,
      2^b ≤ 4*C*(left n k H b D C).card := by
  obtain ⟨D,C,L,f⟩ := FluxGoal.necessary bad
  refine ⟨D,C,L,?_⟩
  intro n k l d H b B
  obtain ⟨J,_,g⟩ := stabilize (by omega : 20*k ≤ 100*n) b D C
  have u := f n k l d J b B
  rw [g J le_rfl] at u
  exact u.trans (Nat.mul_le_mul_left _ (card_le_card (subLeft ..)))

/-- For the fixed list the obvious height obstruction extends all the way
    up to the lower edge of the landing interval. -/
theorem heightWall :
    ∃ D C L : ℕ, ∀ n k : ℕ, L < k → k*k+k ≤ n → ∀ b ∈ cuts n k,
      ∀ H < 2^(b-1), 2^b ≤ 4*C*(left n k H b D C).card := by
  obtain ⟨D,C,L,f⟩ := FluxObstruction.denseLow
  refine ⟨D,C,L,?_⟩
  intro n k l d b B H p
  apply (f n k l d 0 (by positivity) b B).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro z Z
  have a := (mem_Icc.mp (mem_filter.mp (sub _ _ _ _ _ _ Z)).1).1
  refine mem_filter.mpr ⟨Z,?_⟩
  rintro ⟨j,_,h⟩
  exact (p.trans_le a).not_ge (h 0 (Nat.zero_le _))
#print axioms criterion
#print axioms heightWall
end
end FluxCertificate
