-- Lean 4.30.0-rc2. A prediction can use the exact long clock of its own coordinate.
import IslandPortOnline
namespace IslandPortPredictBand
open BandClean GuardSourceGrid GuardSourceTower BandGrid IslandPortOnline
open GuardBloomRich GuardBloomBands IslandPortSubgrid DepthEntropy Filter GateTest
open IslandPortMulti Classical
noncomputable section

variable {L B : ℕ} {D : ℕ → ℕ} {S : Finset ℕ} {I J : ℕ → ℕ → ℕ}
def hits (L B : ℕ) (D : ℕ → ℕ) (S : Finset ℕ) (I J : ℕ → ℕ → ℕ) (Z : (Fin B → ℕ) → ℕ → ℕ → ℝ) :=
  S.filter fun x => ∀ d<B, val D I J x d ∈
    Set.Ico (Z (fun i => top I J x i) d (x%2^(top I J x d-L))) (Z (fun i => top I J x i) d (x%2^(top I J x d-L))+1/2^L)

theorem single (q : Light L B D S I J) (Z : (Fin B → ℕ) → ℕ → ℕ → ℝ) :
    (hits L B D S I J Z).card*2^(gain L*B)<S.card := by
  apply q _ (Finset.filter_subset _ _)
  intro x t y u all d l e
  have X := (Finset.mem_filter.mp t).2 d l
  have Y := (Finset.mem_filter.mp u).2 d l
  have w : (fun i : Fin B => top I J x i)=(fun i : Fin B => top I J y i) :=
    funext fun i => all i i.isLt
  rw [w,e,all d l] at X
  rw [abs_lt]
  constructor <;> linarith [X.1,X.2,Y.1,Y.2]

theorem pairs (q : Light L B D S I J) :
    (∑ y∈S,(IslandPortPairs.near S D I J B L (val D I J y)).card)*
      2^(gain L*B)≤S.card^2 := by
  rw [Finset.sum_mul,pow_two,← smul_eq_mul S.card,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro y _
  apply le_of_lt
  apply q _ (Finset.filter_subset _ _)
  intro x t z u _ d l _
  have X := abs_lt.mp ((Finset.mem_filter.mp t).2 d l)
  have Z := abs_lt.mp ((Finset.mem_filter.mp u).2 d l)
  rw [show (1:ℝ)/2^(L+1)=1/2^L/2 by rw [pow_succ];ring] at X Z
  rw [abs_lt]
  constructor <;> linarith

variable (E : ℕ → Finset ℕ) (paid : Summable (mass E))
include paid
set_option exponentiation.threshold 6400 in
theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∀ᶠ k in atTop, ∃ h, edge k≤h ∧ h<edge (k+1) ∧ width h=k ∧
      ∀ L : ℕ, 64≤L → L≤1024 →
      ∃ B D S I J, Grid h L B D S I J ∧ S⊆(kept E k h).filter (Actor h (kept E k h)) ∧
        Light L B D S I J := by
  filter_upwards [BandClean.twice bad E paid,eventually_ge_atTop (2^6144)] with k q a
  obtain ⟨h,m,n,v⟩ := q
  have e := atBand m n
  have z := (a.trans (grow.id_le k)).trans m
  have hp := (Nat.le_log2 (by have := (Nat.two_pow_pos 6144).trans_le z;omega : h≠0)).mpr z
  have u := GuardBloomRich.actors hp (fun _ b =>
    (Finset.mem_filter.mp (BandBranch.inside b).2).1) v
  refine ⟨h,m,n,e,?_⟩
  intro L p r
  have l : 2^1024≤h := (Nat.pow_le_pow_right (by decide : 0<2)
    (by decide : 1024≤6144)).trans z
  have sub : (kept E k h).filter (Actor h (kept E k h)) ⊆ DepthPool.pool h :=
    fun _ v => (BandBranch.inside (Finset.mem_filter.mp v).1).2
  obtain ⟨_,_,v⟩ := DepthScale.scale l
  have a : L≤DepthScale.width h := by unfold DepthScale.width;omega
  obtain ⟨n,E,T,A,C,s,f⟩ := DepthPacking.buildFrom sub
    (L:=L) (by omega) (by omega) (by omega) (a.trans v) u
  obtain ⟨B,D,S,I,J,g,t,q⟩ := IslandPortOnline.extract f l p r
  exact ⟨B,D,S,I,J,g,t.trans s,q⟩
#print axioms forced
#print axioms single
#print axioms pairs
end
end IslandPortPredictBand
