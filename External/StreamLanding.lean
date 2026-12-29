import StreamWindow
namespace StreamLanding
open Finset Classical CrossScale FloorVisits RapidWeights StreamWindow Filter Topology
noncomputable section
variable {M H m x y z t i : ℕ} {Z : Finset ℕ}

/-- All starts above H that first enter at Z, including those that never enter. -/
def through (H : ℕ) (Z : Finset ℕ) (x : ℕ) :=
  H<x ∧ ∀ z t, Landing H x z t → z ∈ Z

theorem next (x : ℕ) (u : through H Z x) : through H Z (T x) ∨ T x ∈ Z := by
  by_cases h : T x ≤ H
  · exact Or.inr (u.2 (T x) 1 ⟨rfl,h,fun i v => by rw [show i=0 by omega];exact u.1⟩)
  left
  refine ⟨by omega,?_⟩
  intro z t a
  apply u.2 z (1+t)
  rw [Landing,Clock24.shifted]
  refine ⟨a.1,a.2.1,?_⟩
  intro j b
  cases j with
  | zero => exact u.1
  | succ j =>
    rw [Nat.add_comm j 1,Clock24.shifted]
    exact a.2.2 j (by omega)

theorem member (p : H<x) (u : Landing H x z t) (g : z ∈ Z) : through H Z x := by
  refine ⟨p,?_⟩
  intro y i v
  rcases lt_trichotomy t i with h|h|h
  · exact ((v.2.2 t h).not_ge (u.1.le.trans u.2.1)).elim
  · subst i
    rwa [←v.1,u.1]
  · exact ((u.2.2 i h).not_ge (v.1.le.trans v.2.1)).elim

theorem below (w : Window M H m) : H < M := by
  exact w.upper.trans_le ((Nat.pow_le_pow_right (by decide) (Nat.sub_le M.log2 _)).trans
    (Nat.log2_self_le w.pos.ne'))

theorem full (w : Window M H m) (s : Z ⊆ targets H) :
    ((block (through H Z) M).card:ℝ)/M ≤ StreamLimit.fare m +
      StreamLimit.factor m*((Z.card:ℝ)/H) :=
  estimate w s (fun _ v => v.1) next

theorem weight (w : Window M H m) (s : Z ⊆ targets H) :
    (LoadSum.weight M H Z:ℝ)/M ≤ StreamLimit.fare m + StreamLimit.factor m*((Z.card:ℝ)/H) := by
  have sub : pool M H Z ⊆ block (through H Z) M := by
    intro x a
    obtain ⟨z,v,r⟩ := mem_biUnion.mp a
    obtain ⟨q,i,_,g⟩ := mem_filter.mp r
    exact mem_filter.mpr ⟨q,member ((below w).trans_le (mem_Ico.mp q).1) g v⟩
  unfold LoadSum.weight
  rw [←total]
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) (by positivity)).trans (full w s)

theorem uniform (ε : ℝ) (p : 0<ε) :
    ∃ m D : ℕ, 1≤m ∧ 0<D ∧ ∀ M H, Window M H m → ∀ Z ⊆ targets H, D*Z.card ≤ H →
      ((block (through H Z) M).card:ℝ)/M < ε := by
  obtain ⟨m,a,v⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (StreamLimit.decay.eventually (gt_mem_nhds (half_pos p)))).exists
  change StreamLimit.fare m < ε/2 at v
  obtain ⟨D,q⟩ := exists_nat_gt (StreamLimit.factor m/(ε/2))
  have d := (div_lt_iff₀ (half_pos p)).mp q
  have e : 0 < D := Nat.cast_pos.mp
    ((show 0 ≤ StreamLimit.factor m/(ε/2) by unfold StreamLimit.factor;positivity).trans_lt q)
  refine ⟨m,D,a,e,?_⟩
  intro M H w Z s g
  have h := (Nat.two_pow_pos _).trans_le w.lower
  have f : StreamLimit.factor m*((Z.card:ℝ)/H) ≤ ε/2 := by
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    have j : (D:ℝ)*Z.card ≤ H := by exact_mod_cast g
    linarith only [mul_le_mul_of_nonneg_left j (half_pos p).le,
      mul_le_mul_of_nonneg_right d.le (Nat.cast_nonneg (α:=ℝ) Z.card)]
  exact (full w s).trans_lt (by linarith only [v,f])
#print axioms uniform
#print axioms weight
end
end StreamLanding
