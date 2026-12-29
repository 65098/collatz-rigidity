-- Lean 4.30.0-rc2. A local surplus suffices for the full grid plus recursive dense fibres.
import GuardShortClock
namespace GuardShortGrid
open GuardShortForest GuardBloomRich IslandPortSubgrid IslandPortFrameCost DepthEntropy
open IslandPortMulti Classical
noncomputable section

def Packed (E : ℕ → Finset ℕ) (w Q d H h : ℕ) :=
    ∀ L : ℕ, 64≤L → L≤1024 →
      ∃ B D S I J, Grid h L B D S I J ∧
        S⊆(forest E H w Q d h).filter (Actor h (forest E H w Q d h)) ∧
        Costly L B (2^((if L=64 then 39 else L-32)*B)) D S I J ∧ Costly L B (2^(h/256)) D S I J

set_option exponentiation.threshold 6400 in
theorem collect {E w Q d N H} (l : 2^6144≤N) (a : N≤H)
    (f : balance E N+budget w Q d<balance E H) :
    ∃ h, N≤h ∧ h<H ∧ Packed E w Q d H h := by
  obtain ⟨h,m,n,v⟩ := GuardShortForest.select a f
  have z := l.trans m
  have hp := (Nat.le_log2 (by have := (Nat.two_pow_pos 6144).trans_le z;omega : h≠0)).mpr z
  have u := GuardBloomRich.actors hp (fun _ b =>
    (Finset.mem_filter.mp (inside b).2.1).1) v
  refine ⟨h,m,n,?_⟩
  intro L p r
  have l : 2^1024≤h := (Nat.pow_le_pow_right (by decide : 0<2)
    (by decide : 1024≤6144)).trans z
  have sub : (forest E H w Q d h).filter (Actor h (forest E H w Q d h)) ⊆ DepthPool.pool h :=
    fun _ v => (inside (Finset.mem_filter.mp v).1).2.1
  obtain ⟨_,_,v⟩ := DepthScale.scale l
  have a : L≤DepthScale.width h := by unfold DepthScale.width;omega
  obtain ⟨n,E,T,A,C,s,f⟩ := DepthPacking.buildFrom sub
    (L:=L) (by omega) (by omega) (by omega) (a.trans v) u
  obtain ⟨B,D,S,I,J,g,t,q⟩ := IslandPortFrameCost.extract f (by omega) (by omega)
  have c := IslandPortFixed.fixed l p r g q
  refine ⟨B,D,S,I,J,g,t.trans s,?_,?_⟩
  · by_cases b : L=64
    · subst L
      rw [if_pos rfl]
      intro Y z
      have k (x : ℕ) : ∃ y : ℕ → ℝ, x∈S → y∈Y ∧ ∀ i<B,
          val D I J x i ∈ Set.Ico (y i) (y i+1/2^64) := by
        by_cases e : x∈S
        · obtain ⟨y,o⟩ := z x e
          exact ⟨y,fun _ => o⟩
        exact ⟨0,fun h => (e h).elim⟩
      choose y k' using k
      exact FrameAbsorb.sharp (by omega) g.2.1
        (q Y y (fun x e => (k' x e).1) (fun x e => (k' x e).2))
    rw [if_neg b]
    exact c
  intro Y z
  apply lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) ?_) (c Y z)
  have i := g.2.1
  rw [mul_assoc] at i
  rw [Nat.sub_mul]
  have := Nat.mul_le_mul_right B p
  omega
#print axioms collect
end
end GuardShortGrid
