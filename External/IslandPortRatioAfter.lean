-- Lean 4.30.0-rc2. Cost of exact returns at selected depths of genuine sources.
import IslandPortRatioReset
import IslandPortRatioBudget
namespace IslandPortRatioAfter
open IslandPortRatioReduced IslandPortRatioReset IslandPortAverage
open CrossScale Clock24 GateTest IslandRestart Finset Classical StripGateDual
noncomputable section

def Hard (x s R : ℕ) := ∃ t L r : ℕ, s=t+L ∧ run x t%2=1 ∧ 0 < L ∧ 0 < r ∧
  (2:ℤ)^r ∣ diff x t ∧ (2:ℤ)^R ∣ diff x s ∧ r≤L+R ∧ 3^(gap x s+L)≤(2:ℕ)^r

theorem equal {x s R : ℕ} (p : Hard x s R) :
    gap x s=0 ∧ (2:ℤ)^R ∣ diff x s := by
  obtain ⟨t,L,r,rfl,a,b,c,d,e,f,g⟩ := p
  have k := (reset a b c d e f g).1
  exact ⟨by simp [gap,k],e⟩

theorem small {x d i j R : ℕ} (a : ¬(Converges x ↔ Converges (x+1)))
    (f : First d x i) (g : First d (x+1) j) (v : IslandPortMean.Good x d i j)
    (p : Hard x (min i j) R) : R≤8 := by
  obtain ⟨m,n⟩ := equal p
  have k := good a f g v n
  rw [m,pow_zero,mul_one] at k
  by_contra! h
  have := (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 9≤R)).trans k
  omega

theorem sparse {h x : ℕ} (a : 2048≤h) (s : x∈both h) :
    ∃ L U : ℕ → ℕ, Path x (h/2) L ∧ Path (x+1) (h/2) U ∧
      L (h/2)≤6*h ∧ U (h/2)≤6*h ∧ ∀ R : ℕ,
      2^R*((range (h/2)).filter fun d => Hard x (min (L d) (U d)) R).card≤25*h := by
  obtain ⟨L,U,p,q,u,v,w⟩ := IslandPortRatioBudget.rows a s
  refine ⟨L,U,p,q,u,v,fun R => ?_⟩
  let F := (range (h/2)).filter fun d => Hard x (min (L d) (U d)) R
  let r := fun d => if d∈F then R else 0
  have k := w r (by
    intro d _
    unfold r
    split
    next l => exact (equal (mem_filter.mp l).2).2
    simp)
  have c : (∑ _d ∈ F, (2:ℝ)^R) ≤ 25*h := by
    apply le_trans _ k
    apply (sum_le_sum_of_subset_of_nonneg (show F ⊆ range (h/2) from filter_subset _ _)
      (fun i _ _ => by positivity)).trans' 
    apply sum_le_sum
    intro d e
    rw [(equal (mem_filter.mp e).2).1]
    simp [r,e]
  rw [sum_const,nsmul_eq_mul,mul_comm] at c
  exact_mod_cast c
#print axioms small
#print axioms sparse
end
end IslandPortRatioAfter
