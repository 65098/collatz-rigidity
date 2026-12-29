-- Lean 4.30.0-rc2. Weighted deletion inside arbitrary finite collections of mesh intervals.
import GuardClockBands
namespace GuardClockMeshCut
open GuardClockBands StripMesh StripMinimum SlowDepth GateTest GuardArmStrip Filter Classical
noncomputable section

def price (h : ℕ) : ℝ := 1/((h-1).sqrt:ℝ)
def costOf (D : Finset ℕ) := ∑ h ∈ D, price h
def residue (T k : ℕ) (D : Finset ℕ) := ∑ h ∈ zone k \ D, limitRow T h

theorem rowBound : ∃ C : ℝ, 0<C ∧ ∀ T h : ℕ, 2≤h → limitRow T h ≤ C*price h := by
  obtain ⟨C,p,w⟩ := ActiveWalk.allBad
  refine ⟨2*C+1,by linarith,fun T h l => ?_⟩
  let r := (h-1).sqrt
  have a : 1≤r := by exact Nat.sqrt_le_sqrt (show 1≤h-1 by omega)
  have b : r^2+1≤h := by have := Nat.sqrt_le (h-1);unfold r;rw [pow_two];omega
  let U := T+h
  have f : limitRow T h ≤ StripRoot.row U 0 h := by
    unfold limitRow StripRoot.row
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply HubVariance.mono
    intro x v
    by_cases e : 2^h≤x ∧ OpenEdge T x
    · have q := (Nat.two_pow_pos _).trans_le e.1
      have g : 2^h≤x ∧ Strip U 0 x := by
        refine ⟨e.1,survives q (v.trans_le ?_) ⟨stays q (by unfold U;omega) e.2.1,e.2.2⟩ 0⟩
        rw [← pow_succ'];exact Nat.pow_le_pow_right (by decide) (by unfold U;omega)
      simp [WordCover.bit,e,g]
    simp [WordCover.bit,e]
  apply (f.trans (StripRoot.atHeight U 0 h _ b)).trans
  unfold price;rw [← mul_div_assoc (2*C+1),mul_one]
  apply (le_div_iff₀ (by exact_mod_cast a : (0:ℝ)<r)).mpr
  linarith [w r a]

theorem trim : ∃ C : ℝ, 0<C ∧ ∀ T k : ℕ, 1≤k → ∀ D : Finset ℕ,
    seen T k ≤ residue T k D + C*costOf D := by
  obtain ⟨C,p,u⟩ := rowBound
  refine ⟨C,p,fun T k a D => ?_⟩
  unfold seen residue costOf
  rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁:=zone k) (s₂:=D)),Finset.sdiff_inter_self_left,Finset.mul_sum]
  apply add_le_add le_rfl
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.inter_subset_right (s₁:=zone k) (s₂:=D))
    (fun _ _ _ => by unfold price;positivity))
  apply Finset.sum_le_sum
  intro i m
  have := (Finset.mem_Ico.mp (Finset.mem_inter.mp m).1).1
  exact u T i (by omega)

theorem robust (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ δ : ℝ, 0<δ ∧ ∃ K : ℕ, ∀ k≥K, Good k →
    ∀ᶠ T in atTop, ∀ D : Finset ℕ, costOf D≤δ → δ≤residue T k D := by
  obtain ⟨ε,p,a⟩ := forced bad
  obtain ⟨K,b⟩ := eventually_atTop.mp a
  obtain ⟨C,c,g⟩ := trim
  let δ := ε/(C+1)
  refine ⟨δ,by unfold δ;positivity,K+1,fun k l e => ?_⟩
  filter_upwards [stabilized k] with T t
  intro D v
  have q : ε≤seen T k := t.symm ▸ (show ε≤trueMass k from b k (by omega) e)
  have y : δ*(C+1)=ε := div_mul_cancel₀ _ (by positivity)
  linarith [q.trans (g T k (by omega) D),mul_le_mul_of_nonneg_left v c.le]

#print axioms trim
#print axioms robust
end
end GuardClockMeshCut
