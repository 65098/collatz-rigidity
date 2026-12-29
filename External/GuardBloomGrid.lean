-- Lean 4.30.0-rc2. Based on TreeGrid.forced with a common finite cutoff.
import GuardBloomRate
import TreeGrid
namespace GuardBloomGrid
open GuardSourceGrid IslandPortSubgrid IslandPortFrameCost DepthEntropy Filter GateTest
open IslandPortMulti Classical GuardBloomWindow GuardBloomRate
noncomputable section

theorem inside {H h w d x : ℕ} (m : x∈rows (clip H) w d h) : h<H ∧ x∈DepthPool.pool h := by
  have p := GuardSourceGrid.sub _ _ _ _ m
  refine ⟨?_,GuardBloomWindow.sub H h p⟩
  by_contra l
  simp [clip,l] at p

theorem branch {H h w d x : ℕ} (m : x∈rows (clip H) w (d+1) h) :
    ∀ r<2^w, ∃ j y, h+w<j ∧ j<H ∧ y∈rows (clip H) w d j ∧
      y%2^(h+1+w)=x+2^(h+1)*r ∧ Inherits h x y ∧ OrbitWindows.Boundary y := by
  intro r p
  obtain ⟨j,l,y,v,e⟩ := (Finset.mem_filter.mp m).2 r p
  obtain ⟨u,a⟩ := inside v
  have g := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp a).1).1).2
  refine ⟨j,y,l,u,v,e,?_,g.1.1.2⟩
  have z : x+2^(h+1)*(r+2^w*(y/2^(h+1+w)))=y := by
    rw [mul_add,← add_assoc,← mul_assoc,← pow_add,← e,Nat.mod_add_div]
  exact z ▸ inheritAll h x (r+2^w*(y/2^(h+1+w)))

set_option exponentiation.threshold 1200 in
theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ᶠ h : ℕ in atTop, ∃ H, h<H ∧ M H≤2*(M h+reserve+1)+1 ∧
      ∀ L : ℕ, 64≤L → L≤1024 →
      ∃ B D S I J, Grid h L B D S I J ∧ S⊆rows (clip H) (level H) (level H+1) h ∧
        Costly L B (2^((if L=64 then 39 else L-32)*B)) D S I J ∧ Costly L B (2^(h/256)) D S I J := by
  apply frequently_atTop.2
  intro N
  obtain ⟨h,H,a,b,c,u⟩ := window bad (max N (2^1024))
  obtain ⟨m,l⟩ := max_le_iff.mp a
  refine ⟨h,m,H,b,c,?_⟩
  intro L p r
  have sub : rows (clip H) (level H) (level H+1) h ⊆ DepthPool.pool h := fun _ e => (inside e).2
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
#print axioms branch
#print axioms forced
end
end GuardBloomGrid
