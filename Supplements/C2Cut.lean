import ExitOutside
namespace C2Cut
open ExitRecord
open GateTest GuardArmStrip Filter InverseExit Clock24 CrossScale WordCover
open FloorVisits ChargeLanding OddCharge PrimitiveRoots FloorUnion Classical
noncomputable section

def cut (T L B J : ℕ) := ∑ h ∈ Finset.range (min J (T+2)),
  (tally (fun x => (2^h≤x ∧ Strip T L x) ∧ Unseen B x) (2*2^h) : ℝ)/2^h

theorem misses {H B T J : ℕ} (g : 3≤B) (p : (2^H)^2≤B) (l : H≤min J (T+2)) (L : ℕ) :
    mass T L H≤cut T L B J := by
  unfold mass cut
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono l) (fun _ _ _ => by positivity))
  apply Finset.sum_le_sum
  intro h w
  have u : 2*2^h ≤ 2^H := by rw [←pow_succ'];exact Nat.pow_le_pow_right (by decide) (Finset.mem_range.mp w)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  unfold tally
  apply HubVariance.mono
  intro x e
  have d := invisible (x:=x) g ((Nat.pow_le_pow_left (by omega : x+1≤2^H) 2).trans p)
  simp [d]

theorem divergent (bad : ∃ x, 0<x ∧ ¬Converges x) (C : ℝ)
    (J B : ℕ → ℕ) (j : Tendsto J atTop atTop) (b : Tendsto B atTop atTop) :
    ∀ᶠ T in atTop, ∀ L, C < cut T L (B T) (J T) := by
  obtain ⟨H,a⟩ := persistent bad C
  filter_upwards [a,eventually_ge_atTop H,j.eventually (eventually_ge_atTop H),
    b.eventually (eventually_ge_atTop (max 3 ((2^H)^2)))] with T h t p q
  intro L
  exact (h L).trans_le (misses (by omega) (by omega) (by omega) L)

theorem criterion (J B : ℕ → ℕ) (j : Tendsto J atTop atTop) (b : Tendsto B atTop atTop) :
    (∀ x, 0<x → Converges x) ↔ ∃ C : ℝ, ∃ᶠ T in atTop, ∃ L, cut T L (B T) (J T) ≤ C := by
  constructor
  · intro a
    obtain ⟨C,p⟩ := (ExitRecord.criterion B b).mp a
    refine ⟨C,p.mono ?_⟩
    rintro T ⟨L,m⟩
    refine ⟨L,le_trans ?_ m⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (min_le_right _ _)) (fun _ _ _ => by positivity)
  · rintro ⟨C,g⟩ x p
    by_contra e
    apply g
    filter_upwards [divergent ⟨x,p,e⟩ C J B j b] with T h
    rintro ⟨L,u⟩
    exact (h L).not_ge u
#print axioms misses
#print axioms divergent
#print axioms criterion
end
end C2Cut
