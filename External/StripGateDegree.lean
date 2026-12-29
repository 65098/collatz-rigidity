-- Lean 4.30.0-rc2. A large two-sided minimum degree is forced.
import StripGateCore
namespace StripGateDegree
open StripGateAvoid StripGateBridge StripGateDual StripGateCore StripGateClock
open ForestGateFamily ForestGateUniversal GateTest Finset Filter Classical
noncomputable section

theorem polynomial {n h} (a : 5000≤n) (r : InBlock h n) :
    (2*(2^height n+1))*fee h ≤ 2^precision n*(2^24*((n+2)^6)^8) := by
  let R := (n+2)^6
  have l : h≤R := r.2
  have b : 0<R := by unfold R;positivity
  have s : 2^gap R ≤ 12*R := by
    have t := Nat.log2_self_le (show 6*R≠0 by omega)
    unfold gap;rw [pow_succ];omega
  have z : 2*(2^height n+1)≤4*2^height n := by have := Nat.two_pow_pos (height n);omega
  have e : 2^height n≤2^precision n*(12*R)*2 := by
    rw [(tune a r).2.2,pow_succ,pow_add]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ s)
  apply le_trans (Nat.mul_le_mul (z.trans (Nat.mul_le_mul_left _ e))
    (Nat.mul_le_mul (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left (show 6*h+1≤7*R by omega) 4))
      (Nat.pow_le_pow_left (show h+1≤2*R by omega) 3)))
  change _ ≤ 2^precision n*(2^24*R^8)
  rw [show 4*(2^precision n*(12*R)*2)*(6*(7*R)^4*(2*R)^3)=
    2^precision n*((4*12*2*6*7^4*2^3)*R^8) by ring]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide))

theorem eventuallySmall : ∀ᶠ n : ℕ in atTop, 2^24*((n+2)^6)^8≤2^(n/4) := by
  have s := tendsto_pow_const_div_const_pow_of_one_lt 48 (by norm_num : (1:ℝ)<2)
  obtain ⟨N,p⟩ := eventually_atTop.mp (s.eventually
    (gt_mem_nhds (by positivity : (0:ℝ)<1/(2^24*8^48))))
  filter_upwards [eventually_ge_atTop (max (4*N) 12)] with n v
  have r := p (n/4) (by omega)
  rw [div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at r
  rw [← pow_mul]
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show n+2≤n/4*8 by omega) 48)).trans
  rw [mul_pow,mul_left_comm]
  exact_mod_cast r.le

theorem lower : ∀ᶠ n in atTop, ∀ h, InBlock h n → ∀ k, n/4≤h-k →
    2^(h-k-n/4) ≤ degree n h k := by
  filter_upwards [eventuallySmall,eventually_ge_atTop 5000] with n m a
  intro h r k l
  unfold degree
  apply (Nat.le_div_iff_mul_le (by unfold fee;positivity)).mpr
  apply le_trans (Nat.mul_le_mul_left _ ((polynomial a r).trans (Nat.mul_le_mul_left _ m)))
  rw [← pow_add,← pow_add,show h-k-n/4+(precision n+n/4)=precision n+(h-k) by omega]

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ᶠ n in atTop, ∃ h k S, InBlock h n ∧ InBlock k n ∧ n≤h-k ∧
      (S : Edges).Nonempty ∧ stable (2^(h-k-n/4)) S ∧
      ∀ e∈S, Converges e.1 ∧ ¬Converges e.2 ∧ ∃ y, bridge n h k y e.1 e.2 := by
  apply ((StripGateCore.forced bad).and_eventually (lower.and (eventually_ge_atTop 1))).mono
  rintro n ⟨⟨y,I,c,p,f⟩,b,a⟩
  have t : I.Nonempty := card_pos.mp (by omega)
  let k := I.min' t
  let h := I.max' t
  have s : I ⊆ Icc k h := fun i r => mem_Icc.mpr ⟨I.min'_le i r,I.le_max' i r⟩
  have m := c.trans_le (card_le_card s)
  rw [Nat.card_Icc] at m
  have l : k<h := by omega
  have r := (p h (I.max'_mem t)).1
  obtain ⟨z,v,_,e⟩ := f h (I.max'_mem t) k (I.min'_mem t) l
  refine ⟨h,k,core n h k,r,(p k (I.min'_mem t)).1,by omega,⟨_,e⟩,?_,fun _ v => trueEdge v⟩
  intro u g
  have j := (dense n h k).2.1 u g
  have d := b h r k (by omega)
  exact ⟨d.trans_lt j.1,d.trans_lt j.2⟩

#print axioms polynomial
#print axioms eventuallySmall
#print axioms lower
#print axioms forced
end
end StripGateDegree
