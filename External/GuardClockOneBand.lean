-- Lean 4.30.0-rc2. StripGrid + TurnDeadline. No timing assumptions.
import GuardClockMeshCut
import StripGrid
import TurnDeadline
namespace GuardClockOneBand
open GuardClockBands GuardClockMeshCut StripMesh StripMinimum GateTest Filter Classical
open TurnDeadline PrimitiveRoots WordCover Clock24 CrossScale
noncomputable section

def stop (J : ℕ) := 2^(J+7)+1+width (2^(J+7))
def block (J : ℕ) := Finset.Ico (J+1) (stop J)
def missed (d h : ℕ) : ℝ := (Remaining (2^h) d:ℝ)/2^h
def capped (d : ℕ → ℕ) (J : ℕ) :=
  ∑ h ∈ block J, min (price h) (missed (d h) h)

theorem embed (J : ℕ) : ∃ k≥J, Good k ∧ zone k ⊆ block J := by
  obtain ⟨k,a,b,c⟩ := StripGrid.bounded J
  refine ⟨k,a,c,fun h l => ?_⟩
  obtain ⟨p,q⟩ := Finset.mem_Ico.mp l
  have := Nat.pow_le_pow_right (by decide : 0<2) b
  unfold block stop
  apply Finset.mem_Ico.mpr
  unfold width at *
  omega

theorem dominates (T d h : ℕ) : limitRow T h ≤ missed d h := by
  unfold limitRow missed
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply le_trans _ (sandwich _ _).1
  unfold OrbitPower.shell tally
  apply HubVariance.mono
  intro x _
  by_cases v : 2^h≤x ∧ OpenEdge T x
  · have p := GateTest.pos _ T ((Nat.two_pow_pos _).trans_le v.1)
    have q : Converges x := by
      rcases (show run x T=1 ∨ run x T=2 by have := v.2.1;omega) with a|a
      · exact ⟨T,a⟩
      exact ⟨T+1,by rw [run,a];rfl⟩
    have z : 2^h≤x ∧ OrbitWindows.Boundary x := ⟨v.1,q,v.2.2⟩
    simp [bit,v,z]
  simp [bit,v]

theorem floor (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ δ : ℝ, 0<δ ∧ ∃ K : ℕ, ∀ J≥K, ∀ d : ℕ → ℕ, δ≤capped d J := by
  obtain ⟨δ,p,K,w⟩ := robust bad
  refine ⟨δ,p,K,fun J l d => ?_⟩
  obtain ⟨k,a,e,s⟩ := embed J
  obtain ⟨T,g⟩ := (w k (l.trans a) e).exists
  let D := (zone k).filter fun h => price h≤missed (d h) h
  have b (h : ℕ) : 0≤min (price h) (missed (d h) h) := by
    unfold price missed;exact le_min (by positivity) (by positivity)
  by_cases v : costOf D≤δ
  · apply (g D v).trans
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.sdiff_subset.trans s : zone k \ D ⊆ block J) (fun i _ _ => b i))
    apply Finset.sum_le_sum
    intro i m
    obtain ⟨r,t⟩ := Finset.mem_sdiff.mp m
    have f : missed (d i) i<price i := lt_of_not_ge fun q => t (Finset.mem_filter.mpr ⟨r,q⟩)
    rw [min_eq_right f.le]
    exact dominates _ _ _
  apply (le_of_not_ge v).trans
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (show D⊆block J from (Finset.filter_subset _ _).trans s) (fun i _ _ => b i))
  apply Finset.sum_le_sum
  intro i m
  exact (min_eq_left (Finset.mem_filter.mp m).2).symm.le

theorem vanish (all : ∀ x, 0<x → Converges x) (J : ℕ) :
    ∃ d, capped (fun _ => d) J=0 := by
  obtain ⟨d,ok⟩ := common all (2^(stop J))
  refine ⟨d,Finset.sum_eq_zero ?_⟩
  intro h m
  have b : 2*2^h≤2^(stop J) := by
    rw [← pow_succ'];exact Nat.pow_le_pow_right (by decide) (Finset.mem_Ico.mp m).2
  have z : Remaining (2^h) d=0 := by
    apply Nat.eq_zero_of_le_zero
    apply (sandwich _ _).2.trans
    unfold tally;apply FloorUnion.cover _ (fun _ _ => False)
    · intro x v g
      exact False.elim (ok x ((Nat.two_pow_pos _).trans_le g.1) (v.trans_le b) g.2)
    intro i l;omega
  simp only [missed,z,Nat.cast_zero,zero_div]
  exact min_eq_right (by unfold price;positivity)

theorem criterion : (∀ x, 0<x → Converges x) ↔
    ∀ ε : ℝ, 0<ε → ∀ K : ℕ, ∃ J≥K, ∃ d : ℕ → ℕ, capped d J<ε := by
  constructor
  · intro a ε p K
    obtain ⟨d,v⟩ := vanish a K
    exact ⟨K,le_rfl,fun _ => d,v.trans_lt p⟩
  intro u x p
  by_contra q
  obtain ⟨δ,v,K,f⟩ := floor ⟨x,p,q⟩
  obtain ⟨J,l,d,g⟩ := u δ v K
  exact g.not_ge (f J l d)
#print axioms floor
#print axioms criterion
end
end GuardClockOneBand
