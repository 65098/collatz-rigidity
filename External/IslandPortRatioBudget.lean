-- Lean 4.30.0-rc2. All first slope depths of one genuine both-source.
import IslandPortRatioReduced
namespace IslandPortRatioBudget
open IslandPortRatioReduced IslandPortAverage StripGateDual GateTest Finset Classical
open CrossScale Clock24
noncomputable section

theorem rows {h x : ℕ} (a : 2048≤h) (s : x∈both h) :
    ∃ L R : ℕ → ℕ, Path x (h/2) L ∧ Path (x+1) (h/2) R ∧ L (h/2)≤6*h ∧ R (h/2)≤6*h ∧
      ∀ r : ℕ → ℕ, (∀ d<h/2, (2:ℤ)^r d ∣ diff x (min (L d) (R d))) →
      (∑ d ∈ range (h/2), (2:ℝ)^r d / 3^gap x (min (L d) (R d))) ≤ 25*h := by
  obtain ⟨u,v⟩ := mem_filter.mp s
  have f := (mem_filter.mp u).2
  have b := (mem_filter.mp (edgeOf u)).2.2
  have d : ¬(Converges x ↔ Converges (x+1)) := fun e => b.2 (e.mp b.1)
  unfold IslandLadderMass.exceptional at f v
  obtain ⟨L,l,t⟩ := paths (M:=h/2) f (by omega) (by omega)
  obtain ⟨R,g,w⟩ := paths (M:=h/2) v (by omega) (by omega)
  refine ⟨L,R,l,g,t,w,fun r p => ?_⟩
  apply (sum_le_sum (fun i e => lower d (p i (mem_range.mp e)))).trans
  apply (total l g).trans
  exact_mod_cast (by omega : 2*L (h/2)+2*R (h/2)+h/2 ≤ 25*h)

theorem evenRun {x t r : ℕ} (l : odds x (t+r)=odds x t)
    (u : odds (x+1) (t+r)=odds (x+1) t) :
    diff x t=(2:ℤ)^r*diff x (t+r) := by
  have aux {y : ℕ} (s : odds y (t+r)=odds y t) :
      (run y t:ℤ)=2^r*(run y (t+r):ℤ) := by
    clear l u
    induction r with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc,odds] at s
      have q := IslandPortRatioProduct.mono (x:=y) (Nat.le_add_right t k)
      have m : run y (t+k)%2=0 := by omega
      have e : (run y (t+k):ℤ)=2*(run y (t+k+1):ℤ) := by
        rw [run];unfold T;rw [if_pos m];omega
      rw [← add_assoc,pow_succ,mul_assoc,← e];exact ih (by omega)
  unfold diff
  rw [l,u,aux l,aux u,mul_sub,mul_left_comm (2^r:ℤ),mul_left_comm (2^r:ℤ)]
#print axioms rows
#print axioms evenRun
end
end IslandPortRatioBudget
