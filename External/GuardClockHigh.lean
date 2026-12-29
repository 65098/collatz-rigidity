-- Lean 4.30-rc2. The upper layers make a uniformly vanishing contribution.
import GuardClockMeter
namespace GuardClockHigh
open GuardClockMeter GuardClockWall GuardArmStrip GuardRunStack Filter Real
noncomputable section

theorem zero {h T L : ℕ} (z : 128≤h) (v : 3*T≤5*h) :
    rate (remain T L) h=0 := by
  have w : PrimitiveRoots.tally (remain T L h) (2*2^h)=0 := by
    apply Nat.eq_zero_of_le_zero
    apply FloorUnion.cover _ (fun _ _ => False)
    · rintro x _ ⟨⟨u,b⟩,p⟩
      have := GuardClockExit.stripTime z u p b
      omega
    intro j u;omega
  unfold rate;rw [w];simp

def high (T L : ℕ) :=
  ∑ h ∈ Finset.range (T+2), if 3*T≤5*h then
    rate (fun j x => 2^j≤x ∧ Strip T L x) h else 0

theorem tiny (ε : ℝ) (p : 0<ε) :
    ∀ᶠ T in atTop, ∀ L, high T L < ε := by
  let f := fun h => fee 0 h+fee 1 h
  have nn (h : ℕ) : 0≤f h := by unfold f fee rate;positivity
  have s : Summable f := (paid 0).add (paid 1)
  obtain ⟨N,u⟩ := ((tendsto_sum_nat_add f).eventually (gt_mem_nhds p)).exists
  filter_upwards [eventually_ge_atTop (5*(N+128))] with T l
  intro L
  have g (h : ℕ) :
      (if 3*T≤5*h then rate (fun j x => 2^j≤x ∧ Strip T L x) h else 0) ≤
      (if N≤h then f (h-N+N) else 0) := by
    by_cases b : 3*T≤5*h
    · have a := row T L h
      rw [zero (by omega) b,add_zero] at a
      rw [if_pos b,if_pos (by omega : N≤h),Nat.sub_add_cancel (by omega)]
      exact a
    rw [if_neg b]
    split
    · exact nn _
    exact le_rfl
  apply lt_of_le_of_lt (Finset.sum_le_sum (s:=Finset.range (T+2)) (fun h _ => g h))
  rw [← Finset.sum_filter]
  let A := (Finset.range (T+2)).filter (fun h => N≤h)
  have one : Set.InjOn (fun h : ℕ => h-N) (A: Set ℕ) := by
    intro x a y b e
    have i : N≤x := (Finset.mem_filter.mp a).2
    have j : N≤y := (Finset.mem_filter.mp b).2
    dsimp at e;omega
  have v := ((summable_nat_add_iff N).mpr s).sum_le_tsum
    (A.image (fun h => h-N)) (fun _ _ => nn _)
  rw [Finset.sum_image one] at v
  exact v.trans_lt u

#print axioms tiny
end
end GuardClockHigh
