-- Lean 4.30.0-rc2, native density cache.
import GuardClockMeshCut
namespace GuardClockPacking
open GuardClockBands GuardClockMeshCut StripMesh StripMinimum SlowDepth GateTest GuardArmStrip Filter Classical
noncomputable section

theorem family (K n : ℕ) : ∃ S : Finset ℕ, S.card=n ∧
    (S : Set ℕ).PairwiseDisjoint zone ∧ ∀ k∈S, K≤k ∧ Good k := by
  induction n with
  | zero => exact ⟨∅,by simp,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨S,s,d,p⟩ := ih
    obtain ⟨a,l,e⟩ := frequently_atTop.mp often (K+S.sup (fun k => k+1+width k))
    have b (k : ℕ) (h : k∈S) : k+1+width k≤a :=
      (Finset.le_sup (f:=fun i => i+1+width i) h).trans (by omega)
    have z : a∉S := fun h => by have := b a h;omega
    have f (k : ℕ) (h : k∈S) : Disjoint (zone k) (zone a) := by
      apply Finset.disjoint_left.mpr
      intro i x y
      have := (Finset.mem_Ico.mp x).2
      have := (Finset.mem_Ico.mp y).1
      have := b k h
      omega
    refine ⟨insert a S,by rw [Finset.card_insert_of_notMem z,s],?_,?_⟩
    · intro i u j v w
      rcases Finset.mem_insert.mp u with rfl|r
      · rcases Finset.mem_insert.mp v with rfl|t
        · exact (w rfl).elim
        exact (f _ t).symm
      rcases Finset.mem_insert.mp v with rfl|t
      · exact f _ r
      exact d r t w
    intro i u
    rcases Finset.mem_insert.mp u with rfl|r
    · exact ⟨by omega,e⟩
    exact p _ r

def remainder (T H : ℕ) (D : Finset ℕ) :=
  ∑ h ∈ Finset.range H \ D, limitRow T h

theorem packed (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ δ : ℝ, 0<δ ∧ ∀ J n : ℕ, ∃ S : Finset ℕ,
    S.card=n ∧ (S : Set ℕ).PairwiseDisjoint zone ∧ (∀ k∈S, J≤k ∧ Good k) ∧
    ∀ᶠ T in atTop, ∀ H : ℕ, (∀ k∈S, k+1+width k≤H) → ∀ D : Finset ℕ,
    (∀ k∈S, costOf (zone k ∩ D)≤δ) → δ*n ≤ remainder T H D := by
  obtain ⟨δ,p,K,w⟩ := robust bad
  refine ⟨δ,p,fun J n => ?_⟩
  obtain ⟨S,s,d,u⟩ := family (K+J) n
  refine ⟨S,s,d,fun i a => ⟨by have := (u i a).1;omega,(u i a).2⟩,?_⟩
  have b : ∀ᶠ T in atTop, ∀ k∈S, ∀ D : Finset ℕ, costOf D≤δ → δ≤residue T k D := by
    rw [Filter.eventually_all_finset]
    exact fun i a => w i (by have := (u i a).1;omega) (u i a).2
  filter_upwards [b] with T q
  intro H v D l
  have e : (∑ _k ∈ S, δ) ≤ ∑ k ∈ S, ∑ h ∈ zone k \ D, limitRow T h := by
    apply Finset.sum_le_sum
    intro k a
    have y := q k a _ (l k a)
    unfold residue at y
    rwa [Finset.sdiff_inter_self_left] at y
  have m : (S : Set ℕ).PairwiseDisjoint (fun i => zone i \ D) := by
    intro i a j c r
    exact (d a c r).mono Finset.sdiff_subset Finset.sdiff_subset
  rw [Finset.sum_const,nsmul_eq_mul,s,mul_comm,← Finset.sum_biUnion m] at e
  apply e.trans
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro h z
    obtain ⟨i,a,f⟩ := Finset.mem_biUnion.mp z
    obtain ⟨g,r⟩ := Finset.mem_sdiff.mp f
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr ((Finset.mem_Ico.mp g).2.trans_le (v i a)),r⟩
  exact fun _ _ _ => by unfold limitRow;positivity
#print axioms packed
end
end GuardClockPacking
