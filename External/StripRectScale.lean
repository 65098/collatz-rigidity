-- Lean 4.30.0-rc2. Unbounded left size and exponential right size.
import StripRectGreedy
import ForestTriGrowth
namespace StripRectScale
open StripTriGraph StripTriPeel StripTriCost StripRectFilter StripRectPrice
open ForestGateUniversal Filter Finset Classical
noncomputable section
set_option exponentiation.threshold 512
set_option maxRecDepth 4000

def wide (n h m k : ℕ) :=
  1≤n.sqrt ∧ 0<poly n h ∧ n/2≤h-m ∧ n/2≤m-k ∧
    poly n h*(2*poly n h)^n.sqrt≤2^(n/4)
def pattern (n : ℕ) : Pattern := fun h m k _ T =>
  wide n h m k → ∃ X Y : Finset ℕ, X.card=n.sqrt ∧
    2^(m-k-n/4)≤Y.card ∧ T=X ×ˢ Y

theorem tt (s : ℕ) : 2*s≤2^s := by
  induction s with
  | zero => decide
  | succ s ih =>
    rcases Nat.eq_zero_or_pos s with e|e
    · subst s;decide
    rw [pow_succ];omega

theorem forceShape (n : ℕ) (a : 5000≤n) : sufficient n (pattern n) := by
  intro h _ k _ m v c _ T u t s
  by_cases b : wide n h m k
  · obtain ⟨p,g,r,l,x⟩ := b
    let P := poly n h
    let A := lim n h (h-m)
    have hi (d : ℕ) : 2^d<P*(lim n h d+1) := by
      rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul g).mp (Nat.lt_succ_self _)
    have z : (T.image Prod.fst).card≤P*(A+1) :=
      (card_le_card (image_subset_image u)).trans
        ((leftCount a (mem_Ioo.mp v).2 c).trans (hi _).le)
    have q : 2*n.sqrt≤A+1 := by
      apply Nat.le_of_mul_le_mul_left _ g
      apply le_trans _ (hi (h-m)).le
      apply le_trans _ (Nat.pow_le_pow_right (by decide : 0<2) (show n/4≤h-m by omega))
      apply le_trans _ x
      exact Nat.mul_le_mul_left _ ((tt _).trans (Nat.pow_le_pow_left (by omega) _))
    obtain ⟨X,Y,e,d,f⟩ := StripRectGreedy.rect t s z q
    have y : 2^(m-k-n/4)≤Y.card := by
      have w := (hi (m-k)).le.trans (Nat.mul_le_mul_left _ d)
      rw [← mul_assoc] at w
      apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (n/4))
      rw [← pow_add,Nat.add_sub_of_le (show n/4≤m-k by omega)]
      exact w.trans (Nat.mul_le_mul_right _ x)
    have pos : 0<X.card := by omega
    exact ⟨_,f,(card_pos.mp pos).product (card_pos.mp ((Nat.two_pow_pos _).trans_le y)),
      fun _ => ⟨X,Y,e,y,rfl⟩⟩
  exact ⟨T,Subset.rfl,t,fun h => (b h).elim⟩

theorem square : ∀ᶠ s : ℕ in atTop, 2*ForestTriGrowth.C*(s+2)^312 ≤ 2^(s/8) := by
  have r := tendsto_pow_const_div_const_pow_of_one_lt 312 (by norm_num : (1:ℝ)<2)
  have c : 0<ForestTriGrowth.C := by unfold ForestTriGrowth.C;positivity
  obtain ⟨N,p⟩ := eventually_atTop.mp (r.eventually
    (gt_mem_nhds (by positivity : (0:ℝ)<1/((2*ForestTriGrowth.C:ℝ)*16^312))))
  filter_upwards [eventually_ge_atTop (max (8*N) 24)] with n v
  have t := p (n/8) (by omega)
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at t
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show n+2≤n/8*16 by omega) 312)).trans
  rw [mul_pow,mul_left_comm]
  exact_mod_cast t.le

theorem eventual : ∀ᶠ n in atTop, ∀ h, InBlock h n → ∀ m k, n/2≤h-m → n/2≤m-k →
    wide n h m k := by
  obtain ⟨N,v⟩ := eventually_atTop.mp square
  filter_upwards [eventually_ge_atTop ((N+1)^2)] with n l
  intro h r m k d e
  rw [pow_two] at l
  have b := Nat.le_sqrt.mpr l
  have g : 0<h := by have := r.1;omega
  have y : 0<(StripTriStamp.tags n).card := by
    simp only [StripTriStamp.tags,StripGateFixed.stamps,card_product,card_range,StripTriStamp.radix]
    positivity
  refine ⟨by omega,by unfold poly StripGateAvoid.fee;positivity,d,e,?_⟩
  have q : 2*poly n h ≤ 2^(n.sqrt/8) := by
    apply le_trans (Nat.mul_le_mul_left 2 (ForestTriGrowth.polynomial r))
    rw [← mul_assoc,← pow_mul]
    apply le_trans _ (v n.sqrt (by omega))
    have f : n+2≤(n.sqrt+2)^2 := by
      have t := Nat.lt_succ_sqrt n
      nlinarith only [t]
    have e0 := Nat.pow_le_pow_left f (6*26)
    rw [← pow_mul] at e0
    exact Nat.mul_le_mul_left _ e0
  apply le_trans (Nat.mul_le_mul ((show poly n h≤2*poly n h by omega).trans q)
    (Nat.pow_le_pow_left q n.sqrt))
  rw [← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have o := Nat.sqrt_le n
  have w := Nat.mul_le_mul_right n.sqrt (show 8*(n.sqrt/8)≤n.sqrt by omega)
  rw [mul_assoc] at w
  have w' := Nat.mul_le_mul_left n.sqrt (show 1≤n.sqrt by omega)
  rw [mul_one] at w'
  omega

#print axioms forceShape
#print axioms square
#print axioms eventual
end
end StripRectScale
