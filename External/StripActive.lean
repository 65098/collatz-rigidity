-- Lean 4.30.0-rc2. Charge a varying absolute time to at most 16 shell indices.
import StripSource
namespace StripActive
open PrimitiveRoots WordCover Classical Clock24 CrossScale IslandLadder IslandRestart
open GuardArmWalk
noncomputable section

def Gate (h t j r : ℕ) :=
    3^odds (r+j) t*2^(h/8)≤2^t ∧ 2^t≤2*(3^odds (r+j) t*2^(h/8))

theorem close {h H t j r : ℕ} (a : Gate h t j r) (b : Gate H t j r) : h<H+16 := by
  have e := a.1.trans b.2
  rw [mul_left_comm] at e
  have p := Nat.le_of_mul_le_mul_left e (by positivity : 0<3^odds (r+j) t)
  rw [← pow_succ'] at p
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp p
  omega

theorem gate {h x j t : ℕ} (p : First (h/8) (x+j) t) : Gate h t j (x%2^t) := by
  have w := (DeepFork.shadow (x%2^t+j) (x/2^t) t).1
  rw [Nat.add_right_comm,Nat.mod_add_div] at w
  unfold Gate
  rw [← w]
  exact ⟨p.1,before p⟩

def paidAt (K : ℕ → ℕ) (j h t r : ℕ) :=
  AdjacentSmall.active (K t) t r ∧ Gate h t j r
def occurred (K : ℕ → ℕ) (j h x : ℕ) :=
  ∃ t≤h, paidAt K j h t (x%2^t)
def bill (K : ℕ → ℕ) (j h t : ℕ) :=
    (tally (paidAt K j h t) (2^t):ℝ)/2^t

theorem vertical (K : ℕ → ℕ) (j t M : ℕ) :
    (∑ h ∈ Finset.range M, bill K j h t) ≤ 16*ActiveWalk.rate (K t) t := by
  unfold bill ActiveWalk.rate
  rw [← Finset.sum_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp_rw [asSum]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r _
  let S := (Finset.range M).filter (fun h => paidAt K j h t r)
  have u : (∑ h ∈ Finset.range M, (bit (paidAt K j h t r):ℝ)) = (S.card:ℝ) := by
    simp [bit,S]
  rw [u]
  by_cases p : S.Nonempty
  · let H := S.min' p
    have f := (Finset.mem_filter.mp (S.min'_mem p)).2
    have b : S⊆Finset.Ico H (H+16) := by
      intro i l
      exact Finset.mem_Ico.mpr ⟨Finset.min'_le _ _ l,close (Finset.mem_filter.mp l).2.2 f.2⟩
    have e : S.card≤16 := (Finset.card_le_card b).trans (by simp)
    rw [bit,if_pos f.1,Nat.cast_one,mul_one]
    exact_mod_cast e
  rw [Finset.not_nonempty_iff_eq_empty.mp p,Finset.card_empty,Nat.cast_zero];positivity

theorem horizontal (K : ℕ → ℕ) (j h M : ℕ) (v : h<M) :
    GuardRunStack.rate (occurred K j) h ≤ 2*∑ t ∈ Finset.range M, bill K j h t := by
  let P (t x : ℕ) := paidAt K j h t (x%2^t)
  have g (t : ℕ) (p : t≤h) :
      (tally (P t) (2*2^h):ℝ)/2^h=2*bill K j h t := by
    have e : tally (P t) (2*2^h) = 2^(h+1-t)*tally (paidAt K j h t) (2^t) := by
      rw [← AdjacentSmall.repeatCount _ _ (Nat.two_pow_pos _) (2^(h+1-t)),← pow_add,
        Nat.sub_add_cancel (by omega),pow_succ']
    rw [e];unfold bill;push_cast
    rw [← mul_div_assoc,div_eq_div_iff (by positivity) (by positivity),
      mul_right_comm,← pow_add,Nat.sub_add_cancel (by omega),pow_succ']
    ring
  have w : (tally (occurred K j h) (2*2^h):ℝ) ≤
      ∑ t ∈ Finset.range (h+1), (tally (P t) (2*2^h):ℝ) := by
    simp_rw [asSum]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro x _
    by_cases a : occurred K j h x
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

theorem paid {K : ℕ → ℕ} (p : Summable (fun t => ActiveWalk.rate (K t) t)) (j : ℕ) :
    Summable (GuardRunStack.rate (occurred K j)) := by
  apply summable_of_sum_range_le (c:=2*(16*∑' t, ActiveWalk.rate (K t) t))
    (fun h => by unfold GuardRunStack.rate;positivity)
  intro M
  apply le_trans (Finset.sum_le_sum (fun h l => horizontal K j h M (Finset.mem_range.mp l)))
  rw [← Finset.mul_sum,Finset.sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_left (p.sum_le_tsum (Finset.range M)
    (fun t _ => by unfold ActiveWalk.rate;positivity)) (by norm_num : (0:ℝ)≤16))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun t _ => vertical K j t M

theorem power {a b : ℕ} (p : 4*b<a) (j : ℕ) :
    Summable (GuardRunStack.rate (occurred (ActiveWalk.window a b) j)) :=
  paid (ActiveWalk.Sharp.power p) j

theorem large {K : ℕ → ℕ} {x j t h : ℕ} (d : AdjacentSmall.diff x) (u : t≤h)
    (w : First (h/8) (x+j) t) (g : ¬occurred K j h x) : K t<AdjacentSmall.gap x t := by
  by_contra! a
  exact g ⟨t,u,AdjacentSmall.charge d a,gate w⟩
#print axioms power
#print axioms large
end
end StripActive
