-- Lean 4.30.0-rc2, density bridge MovingGoal + StripMesh.
import MovingGoal
import StripMesh
namespace GuardClockBands
open StripMesh StripMinimum SlowDepth GateTest GuardArmStrip Filter Classical
noncomputable section

def zone (k : ℕ) := Finset.Ico (k+1) (k+1+width k)
def seen (T k : ℕ) := ∑ h ∈ zone k, limitRow T h
def trueMass (k : ℕ) := band k (width k)
def lateMass (T k : ℕ) := trueMass k-seen T k

theorem stabilized (k : ℕ) : ∀ᶠ T in atTop, seen T k=trueMass k := by
  let m := k+1
  let n := m+width k
  filter_upwards [same m,same n,eventually_ge_atTop n] with T a b t
  obtain ⟨L,u⟩ := (UniformMinimum.uniform T).exists
  have v : m≤n := Nat.le_add_right _ _
  unfold seen zone
  rw [Finset.sum_Ico_eq_sub _ v,← u n (by omega),← u m (by omega),b L,a L,
    ← Finset.sum_Ico_eq_sub _ v, Finset.sum_Ico_eq_sum_range]
  unfold n m;rw [Nat.add_sub_cancel_left];rfl

theorem increasing {T U : ℕ} (e : T≤U) (k : ℕ) : seen T k ≤ seen U k := by
  apply Finset.sum_le_sum
  intro h _
  unfold limitRow
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply HubVariance.mono
  intro x _
  by_cases b : 2^h ≤ x ∧ OpenEdge T x
  · have a : 2^h ≤ x ∧ OpenEdge U x :=
      ⟨b.1,stays ((Nat.two_pow_pos h).trans_le b.1) e b.2.1,b.2.2⟩
    simp [WordCover.bit,b,a]
  simp [WordCover.bit,b]

theorem nonneg (T k : ℕ) : 0≤lateMass T k := by
  obtain ⟨U,p,q⟩ := ((stabilized k).and (eventually_ge_atTop T)).exists
  exact sub_nonneg.mpr ((increasing q k).trans p.le)

theorem budget {S : Finset ℕ} {H T : ℕ} (d : (S : Set ℕ).PairwiseDisjoint zone)
    (v : ∀ k∈S, k+1+width k≤H) :
    (∑ k ∈ S, seen T k)≤perm T H := by
  unfold seen perm
  rw [← Finset.sum_biUnion d]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro h e
    obtain ⟨k,b,u⟩ := Finset.mem_biUnion.mp e
    exact Finset.mem_range.mpr ((Finset.mem_Ico.mp u).2.trans_le (v k b))
  exact fun _ _ _ => by unfold limitRow;positivity

theorem split (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ ε : ℝ, 0<ε ∧ ∃ K : ℕ, ∀ (S : Finset ℕ) (H T L : ℕ),
    (S : Set ℕ).PairwiseDisjoint zone → (∀ k∈S, K≤k ∧ Good k ∧ k+1+width k≤H) →
    H≤T+1 → ε*S.card ≤ mass T L H + ∑ k ∈ S, lateMass T k := by
  obtain ⟨ε,p,a⟩ := forced bad
  obtain ⟨K,b⟩ := eventually_atTop.mp a
  refine ⟨ε,p,K,fun S H T L d v l => ?_⟩
  have q := (budget (T:=T) d (H:=H) (fun i e => (v i e).2.2)).trans (MovingGoal.lower T L H l)
  have u : (∑ _k ∈ S, ε) ≤ ∑ k ∈ S, trueMass k :=
    Finset.sum_le_sum fun k e => b k (v k e).1 (v k e).2.1
  rw [Finset.sum_const,nsmul_eq_mul,mul_comm] at u
  unfold lateMass;rw [Finset.sum_sub_distrib];linarith

#print axioms stabilized
#print axioms split
end
end GuardClockBands
