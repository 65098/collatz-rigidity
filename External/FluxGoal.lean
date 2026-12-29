import FluxObstruction
namespace FluxGoal
open Finset Classical NearLanding NearSites FluxSites FluxHeight
noncomputable section

theorem necessary (bad : ∃ x, 0 < x ∧ ¬GateTest.Converges x) :
    ∃ D C L : ℕ, ∀ n k : ℕ, L < k → k*k+k ≤ n → ∀ H, ∀ b ∈ cuts n k,
      2^b ≤ 4*C*(selected n k H b D C).card := by
  obtain ⟨D,C,L,_,f⟩ := FluxPeak.necessary bad
  exact ⟨D,C,L,fun n k a e H b B => dense (f n k a e H b B)⟩

def Bound := ∀ D C L : ℕ, ∃ n k : ℕ, L < k ∧ k*k+k ≤ n ∧
  ∃ H ≥ 2, ∃ b ∈ cuts n k, 4*C*(selected n k H b D C).card < 2^b

theorem sufficient (p : Bound) : DensityTargets.ZeroLower := by
  apply DensityTargets.criterion.mpr
  intro x h
  by_contra e
  obtain ⟨D,C,L,f⟩ := necessary ⟨x,h,e⟩
  obtain ⟨n,k,l,d,H,_,b,B,z⟩ := p D C L
  exact z.not_ge (f n k l d H b B)

theorem old (p : SyracuseCriterion.Bound) : Bound := by
  intro D C L
  obtain ⟨n,k,a,d,H,u,b,B,w⟩ := p (4*C) L
  exact ⟨n,k,a,d,H,u,b,B,(Nat.mul_le_mul_left _ (card_le_card (sub ..))).trans_lt w⟩

theorem exactTest : Bound ↔ ∀ D C L : ℕ, ∃ n k : ℕ, L < k ∧ k*k+k ≤ n ∧
    ∃ b ∈ cuts n k, 4*C*(residual n k b D C).card < 2^b := by
  constructor
  · intro p D C L
    obtain ⟨n,k,a,d,H,_,b,B,w⟩ := p D C L
    have v : residual n k b D C ⊆ selected n k H b D C := by
      intro z Z
      obtain ⟨X,e⟩ := mem_filter.mp Z
      exact (stable e).mpr X
    exact ⟨n,k,a,d,b,B,(Nat.mul_le_mul_left _ (card_le_card v)).trans_lt w⟩
  intro p D C L
  obtain ⟨n,k,a,d,b,B,w⟩ := p D C L
  obtain ⟨H,j,g⟩ := stabilize (by omega : 20*k ≤ 100*n) b D C
  exact ⟨n,k,a,d,H,j,b,B,by rw [g H le_rfl];exact w⟩

theorem equivalence : Bound ↔ ∀ x, 0 < x → GateTest.Converges x := by
  refine ⟨fun p => DensityTargets.criterion.mp (sufficient p),?_⟩
  intro h
  apply exactTest.mpr
  intro D C L
  let k := L+1
  let n := k*k+k
  let b := 100*n-k
  have empty : residual n k b D C = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z Z
    obtain ⟨S,e⟩ := mem_filter.mp Z
    have l := (mem_Icc.mp (mem_filter.mp (sub _ _ _ _ _ _ S)).1).1
    exact e (h z ((Nat.two_pow_pos _).trans_le l))
  exact ⟨n,k,Nat.lt_succ_self _,le_rfl,b,mem_Icc.mpr (by unfold b;omega),
    by rw [empty,card_empty,mul_zero];exact Nat.two_pow_pos _⟩

#print axioms equivalence
end
end FluxGoal
