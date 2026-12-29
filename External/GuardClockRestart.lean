-- Lean 4.30-rc2. Interface to restart estimates for arbitrary shell-dependent k.
import GuardClockTrack
import IslandRestartClock
namespace GuardClockRestart
open GuardRunStack GuardArmStrip PrimitiveRoots Filter WordCover Classical
open GuardClockTrack
noncomputable section

theorem track {k x : ℕ} (e : IslandRestartClock.Chain k x) : Track k x := by
  intro i l
  have := IslandRestartClock.extend e i (by omega)
  omega

theorem tooLate {h k T L x : ℕ} (a : 16≤k) (b : 8*k≤h) (c : h≤10*k)
    (l : 2^h≤x) (g : IslandRestartClock.Chain k x) (w : Strip T L x) :
    2*h<T := by
  have := delay b l (track g) (T:=T) (w ⟨0,by omega⟩)
  omega

def tailMass (T L : ℕ) :=
  ∑ h ∈ Finset.range (T+2), if T≤2*h then
    rate (fun j x => 2^j≤x ∧ Strip T L x) h else 0

theorem tiny (P : ℕ → ℕ → Prop) (s : Summable (rate P))
    (early : ∀ᶠ h in atTop, ∀ T L x, T≤2*h → 2^h≤x → Strip T L x → P h x)
    (ε : ℝ) (p : 0<ε) : ∀ᶠ T in atTop, ∀ L, tailMass T L<ε := by
  obtain ⟨H,f⟩ := eventually_atTop.1 early
  obtain ⟨N,u⟩ := ((tendsto_sum_nat_add (rate P)).eventually (gt_mem_nhds p)).exists
  filter_upwards [eventually_ge_atTop (2*(N+H))] with T l
  intro L
  have g (h : ℕ) :
      (if T≤2*h then rate (fun j x => 2^j≤x ∧ Strip T L x) h else 0) ≤
      (if N≤h then rate P (h-N+N) else 0) := by
    by_cases b : T≤2*h
    · rw [if_pos b,if_pos (by omega : N≤h),Nat.sub_add_cancel (by omega)]
      unfold rate
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Nat.cast_le.mpr
      unfold tally
      apply HubVariance.mono
      intro x _
      by_cases a : 2^h≤x ∧ Strip T L x
      · simp [bit,a.1,a.2,f h (by omega) T L x b a.1 a.2]
      simp [bit,a]
    rw [if_neg b]
    split
    · unfold rate;positivity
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
    (A.image (fun h => h-N)) (fun _ _ => by unfold rate;positivity)
  rw [Finset.sum_image one] at v
  exact v.trans_lt u

theorem reduce (k : ℕ → ℕ)
    (r : ∀ᶠ h in atTop, 16≤k h ∧ 8*k h≤h ∧ h≤10*k h)
    (s : Summable (rate (fun h x => ¬IslandRestartClock.Chain (k h) x)))
    (ε : ℝ) (p : 0<ε) : ∀ᶠ T in atTop, ∀ L, tailMass T L<ε := by
  apply tiny _ s _ ε p
  filter_upwards [r] with h d
  exact fun _ _ _ v l w g => v.not_gt (tooLate d.1 d.2.1 d.2.2 l g w)

#print axioms reduce
end
end GuardClockRestart
