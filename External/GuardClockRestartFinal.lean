-- Lean 4.30-rc2. Two restarts: high strip tail, distinct-clock distance, record floor.
import GuardClockTrack
import IslandRestartMass
namespace GuardClockRestartFinal
open GuardClockTrack IslandRestartMass CrossScale Clock24 ChargeLanding GuardArmStrip
open GuardRunStack PrimitiveRoots WordCover Filter Classical
noncomputable section

theorem late {h T x L : ℕ} (a : 4096≤h) (p : IslandRestartClock.Track (h/8) x)
    (l : 2^h≤x) (w : Strip T L x) : 12*h<5*T := by
  have f : run x T≤2 := (w ⟨0,by omega⟩).1
  have u := (Nat.mul_le_mul_left _ l).trans ((OddCharge.ordered x T).trans
    (Nat.mul_le_mul_left _ f))
  rw [← pow_succ] at u
  have z := Nat.pow_le_pow_left u 12
  rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm (odds x T),pow_mul 3] at z
  have v := (Nat.mul_le_mul_right (2^(h*12))
    (Nat.pow_le_pow_left (by decide : 2^19≤3^12) (odds x T))).trans z
  rw [← pow_mul,← pow_add] at v
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp v
  let n := 14*(h/8)+2*(h/8/3)
  have r : n≤T := by
    by_contra! b
    have := p T b.le
    unfold n at b;omega
  have := p n le_rfl
  have g := splitOdds x n (T-n)
  rw [Nat.add_sub_of_le r] at g
  unfold n at *;omega

theorem wall {h x i j : ℕ} (a : 128≤h) (q : ¬failure h x) (l : 2^h≤x)
    (u : i≤14*(h/8)) (v : j≤14*(h/8)) (d : i≠j) :
    2^(2*(h/8))<ClockSpread.gap (run x i) (run (x+1) j) := by
  have g {z} (f : IslandRestartClock.Track (h/8) z) : Track (h/8) z := by
    intro t b
    have := f t (by omega)
    omega
  have p := g (z:=x) (not_not.mp fun b => q (.inl b))
  have s := g (z:=x+1) (not_not.mp fun b => q (.inr b))
  have z := (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 8*(h/8)≤h)).trans l
  by_contra! m
  by_cases b : j≤ i
  · rw [← Nat.add_sub_of_le b] at u m
    have := clocks (by omega) z le_rfl (Nat.le_succ _) (by omega : x≤x+1) le_rfl p s u m
    omega
  have c : i≤j := by omega
  rw [← Nat.add_sub_of_le c] at v m
  unfold ClockSpread.gap at m
  rw [add_comm] at m
  have := clocks (by omega) z (by omega : x≤x+1) le_rfl le_rfl (Nat.le_succ _) s p v m
  omega
def tailMass (T L : ℕ) :=
  ∑ h ∈ Finset.range (T+2), if 5*T≤12*h then
    rate (fun j x => 2^j≤x ∧ Strip T L x) h else 0

theorem tiny (P : ℕ → ℕ → Prop) (s : Summable (rate P))
    (early : ∀ᶠ h in atTop, ∀ T L x, 5*T≤12*h → 2^h≤x → Strip T L x → P h x)
    (ε : ℝ) (p : 0<ε) : ∀ᶠ T in atTop, ∀ L, tailMass T L<ε := by
  obtain ⟨H,f⟩ := eventually_atTop.1 early
  obtain ⟨N,u⟩ := ((tendsto_sum_nat_add (rate P)).eventually (gt_mem_nhds p)).exists
  filter_upwards [eventually_ge_atTop (12*(N+H))] with T l
  intro L
  have g (h : ℕ) :
      (if 5*T≤12*h then rate (fun j x => 2^j≤x ∧ Strip T L x) h else 0) ≤
      (if N≤h then rate P (h-N+N) else 0) := by
    by_cases b : 5*T≤12*h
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

theorem vanishing (ε : ℝ) (p : 0<ε) : ∀ᶠ T in atTop, ∀ L, tailMass T L<ε := by
  apply tiny failure paid _ ε p
  filter_upwards [eventually_ge_atTop 4096] with h a
  intro T L x b l w
  by_contra g
  exact b.not_gt (late a (not_not.mp fun f => g (.inl f)) l w)

#print axioms wall
#print axioms vanishing
end
end GuardClockRestartFinal
