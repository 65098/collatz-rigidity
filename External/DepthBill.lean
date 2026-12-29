import StripSigned

namespace DepthBill
open StripActive StripSigned PrimitiveRoots GuardArmWalk WordCover Classical
noncomputable section

def event (j h d x : ℕ) := ∃ t≤h, paidAt K j (8*d) t (x%2^t)

private theorem horizontal (j h d M : ℕ) (v : h<M) :
    GuardRunStack.rate (event j · d) h ≤ 2*∑ t ∈ Finset.range M, bill K j (8*d) t := by
  let P (t x : ℕ) := paidAt K j (8*d) t (x%2^t)
  have g (t : ℕ) (p : t≤h) :
      (tally (P t) (2*2^h):ℝ)/2^h=2*bill K j (8*d) t := by
    have e : tally (P t) (2*2^h) = 2^(h+1-t)*tally (paidAt K j (8*d) t) (2^t) := by
      rw [← AdjacentSmall.repeatCount _ _ (Nat.two_pow_pos _) (2^(h+1-t)),← pow_add,
        Nat.sub_add_cancel (by omega),pow_succ']
    rw [e];unfold bill;push_cast
    rw [← mul_div_assoc,div_eq_div_iff (by positivity) (by positivity),
      mul_right_comm,← pow_add,Nat.sub_add_cancel (by omega),pow_succ']
    ring
  have w : (tally (event j h d) (2*2^h):ℝ) ≤
      ∑ t ∈ Finset.range (h+1), (tally (P t) (2*2^h):ℝ) := by
    simp_rw [asSum]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro x _
    by_cases a : event j h d x
    · rw [bit,if_pos a]
      obtain ⟨t,e,f⟩ := a
      apply le_trans _ (Finset.single_le_sum (f:=fun i => (bit (P i x):ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le e)))
      simp [bit,show P t x from f]
    rw [bit,if_neg a,Nat.cast_zero];positivity
  apply le_trans (div_le_div_of_nonneg_right w (by positivity : 0≤(2:ℝ)^h))
  rw [Finset.sum_div,Finset.mul_sum]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono v) (fun i _ _ => by unfold bill;positivity))
  exact Finset.sum_le_sum (fun t l => (g t (Nat.lt_succ_iff.mp (Finset.mem_range.mp l))).le)

private theorem average (f : ℕ → ℝ) (nn : ∀ d, 0≤f d) (M : ℕ) :
    (∑ h ∈ Finset.range M, (∑ d ∈ Finset.Icc (h/16) (h/8), f d)/((h:ℝ)+1)) ≤
    16*∑ d ∈ Finset.range M, f d := by
  let g (h d : ℕ) := if d ∈ Finset.Icc (h/16) (h/8) then f d/((d:ℝ)+1) else 0
  have row (h : ℕ) (l : h ∈ Finset.range M) :
      (∑ d ∈ Finset.Icc (h/16) (h/8), f d)/((h:ℝ)+1) ≤ ∑ d ∈ Finset.range M, g h d := by
    unfold g
    rw [Finset.sum_div,← Finset.sum_filter]
    have eq : (Finset.range M).filter (fun d => d ∈ Finset.Icc (h/16) (h/8)) =
        Finset.Icc (h/16) (h/8) := by
      ext d
      simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Icc]
      have := Finset.mem_range.mp l
      omega
    rw [eq]
    apply Finset.sum_le_sum
    intro d p
    have := Finset.mem_Icc.mp p
    exact div_le_div_of_nonneg_left (nn d) (by positivity)
      (by exact_mod_cast (show d+1≤h+1 by omega))
  apply le_trans (Finset.sum_le_sum row)
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d _
  unfold g
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have c : ((Finset.range M).filter fun h => d ∈ Finset.Icc (h/16) (h/8)).card ≤ 16*(d+1) := by
    apply le_trans _ (Finset.card_range _).le
    apply Finset.card_le_card
    intro h p
    have := Finset.mem_Icc.mp (Finset.mem_filter.mp p).2
    exact Finset.mem_range.mpr (by omega)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have b := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr c) (nn d)
  push_cast at b
  exact b.trans (le_of_eq (by ring))

theorem paid (j : ℕ) : Summable (fun h : ℕ =>
    (∑ d ∈ Finset.Icc (h/16) (h/8), GuardRunStack.rate (event j · d) h) / ((h:ℝ)+1)) := by
  have p : Summable (fun t => ActiveWalk.rate (K t) t) :=
    ActiveWalk.Sharp.power (by decide : 4*1<5)
  apply summable_of_sum_range_le (c:=16*(2*(16*∑' t, ActiveWalk.rate (K t) t)))
  · intro h
    unfold GuardRunStack.rate
    positivity
  intro M
  apply le_trans _ ((average (fun d => 2*∑ t ∈ Finset.range M, bill K j (8*d) t)
    (by intro d; unfold bill; positivity) M).trans _)
  · apply Finset.sum_le_sum
    intro h l
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact Finset.sum_le_sum fun d _ => horizontal j h d M (Finset.mem_range.mp l)
  rw [← Finset.mul_sum,Finset.sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_left (p.sum_le_tsum (Finset.range M)
    (fun t _ => by unfold ActiveWalk.rate; positivity)) (by norm_num : (0:ℝ)≤16))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  apply le_trans _ (vertical K j t (8*M))
  let u := fun d : ℕ => 8*d
  have i : Set.InjOn u ↑(Finset.range M) := by
    intro a _ b _ e
    unfold u at e
    omega
  have sub : (Finset.range M).image u ⊆ Finset.range (8*M) := by
    intro h l
    obtain ⟨d,r,rfl⟩ := Finset.mem_image.mp l
    have := Finset.mem_range.mp r
    exact Finset.mem_range.mpr (by unfold u; omega)
  have z := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun h => bill K j h t) sub
    (by intro h _ _; unfold bill; positivity)
  rw [Finset.sum_image i] at z
  exact z

open Lean in
run_cmd do
  for (n,deps) in #[
      (``horizontal, #[`AdjacentSmall.repeatCount, `DepthBill.event]),
      (``average, #[`Finset.sum_comm]),
      (`DepthBill.paid, #[``horizontal, ``average, `StripActive.vertical,
        `ActiveWalk.Sharp.power, `Finset.sum_image])] do
    let some ci := (← getEnv).find? n | throwError "Missing {n}"
    let axs ← collectAxioms n
    unless axs.all (fun ax => [`propext, `Quot.sound, `Classical.choice].contains ax) do
      throwError "Unexpected axioms {n} {axs}"
    for dep in deps do
      unless ci.getUsedConstantsAsSet.contains dep do throwError "Missing dependency {dep}"
    logInfo m!"Checked {n} {axs}"
end
end DepthBill
