-- Lean 4.30.0-rc2. Exponential length tail for deep return starts.
import IslandPortRatioAfter
import IslandPortRatioSpan
namespace IslandPortRatioTail
open CrossScale Clock24 GateTest IslandPortRatioReduced IslandPortAverage StripGateDual Finset Classical
noncomputable section

def start (x t m : ℕ) := ∃ L r R : ℕ, m≤L ∧ run x t%2=1 ∧ 0 < L ∧ 0 < r ∧
    (2:ℤ)^r ∣ diff x t ∧ (2:ℤ)^R ∣ diff x (t+L) ∧ r≤L+R ∧ 3^(gap x (t+L)+L)≤(2:ℕ)^r

theorem weight {x t m : ℕ} (c : ¬(Converges x ↔ Converges (x+1))) (h : start x t m) :
    (3/2:ℝ)^m ≤ price x t := by
  obtain ⟨L,r,R,b,a,l,v,p,u,w,s⟩ := h
  have k := IslandPortRatioSpan.cheap a l v p u w s
  apply (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤3/2) b).trans
  apply le_trans _ (lower c p)
  rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  have f := (Nat.pow_le_pow_right (by decide : 0<3) (Nat.le_add_left L (gap x (t+L)))).trans s
  exact_mod_cast Nat.mul_le_mul f k.le

theorem tail {h x : ℕ} (a : 2048≤h) (s : x∈both h) :
    ∃ L U : ℕ → ℕ, Path x (h/2) L ∧ Path (x+1) (h/2) U ∧
      L (h/2)≤6*h ∧ U (h/2)≤6*h ∧ ∀ m : ℕ,
      3^m*((range (h/2)).filter fun d => start x (min (L d) (U d)) m).card≤25*h*2^m := by
  obtain ⟨L,U,p,q,u,v,_⟩ := IslandPortRatioBudget.rows a s
  have b := (mem_filter.mp (edgeOf (mem_filter.mp s).1)).2.2
  have c : ¬(Converges x ↔ Converges (x+1)) := fun e => b.2 (e.mp b.1)
  refine ⟨L,U,p,q,u,v,fun m => ?_⟩
  let F := (range (h/2)).filter fun d => start x (min (L d) (U d)) m
  have j : (∑ _d ∈ F, (3/2:ℝ)^m) ≤ 25*h := by
    apply le_trans _ ((total p q).trans (show 2*(L (h/2):ℝ)+2*(U (h/2):ℝ)+((h/2:ℕ):ℝ)≤25*h by
      exact_mod_cast (by omega : 2*L (h/2)+2*U (h/2)+h/2≤25*h)))
    apply (sum_le_sum_of_subset_of_nonneg (show F ⊆ range (h/2) from filter_subset _ _)
      (fun i _ _ => by unfold price;positivity)).trans'
    exact sum_le_sum (fun i e => weight c (mem_filter.mp e).2)
  rw [sum_const,nsmul_eq_mul,div_pow,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm] at j
  exact_mod_cast j
#print axioms weight
#print axioms tail
end
end IslandPortRatioTail
