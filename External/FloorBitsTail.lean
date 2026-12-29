import FloorEnergy
import FloorShift

/-! An initial linear fraction of binary levels has arbitrarily small
energy. A counterexample would force energy uniformly above that range. -/
namespace FloorBitsTail
open Finset Filter FloorBits FloorForce FloorShift Q3ShellCount
open FuseWarm FuseTime GateTest
noncomputable section
variable {h s T H R : ℕ} {A : Finset ℕ}

theorem variance (a : A ⊆ box h) (l : s≤h) :
    (∑ r ∈ range s, B A h r) ≤ deviation A h s := by
  let p := (A.card:ℝ)/2^h
  have avg_sum : ∑ u ∈ range (2^s), avg A h s u = p*2^s := by
    unfold avg p
    rw [←sum_div,←Nat.cast_sum,partition,show h=(h-s)+s from (Nat.sub_add_cancel l).symm]
    rw [Nat.add_sub_cancel,pow_add]
    field_simp
  rw [←Nat.Ico_zero_eq_range,FloorBits.segment _ (by omega) l,base]
  change (∑ u ∈ range (2^s), (avg A h s u)^2)/2^s-p^2 ≤ deviation A h s
  have q : p^2 = (∑ u ∈ range (2^s), avg A h s u * p)/2^s := by
    rw [←sum_mul,avg_sum]
    field_simp
  rw [q,←sub_div,←sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro u m
  have d : avg A h s u ≤ 1 := by
    have t := (card_le_card (show col A s u ⊆ col (box h) s u from
      filter_subset_filter _ a)).trans (capacity l (mem_range.mp m)).le
    apply (div_le_one (by positivity : 0<(2:ℝ)^(h-s))).mpr
    exact_mod_cast t
  have z : 0 ≤ avg A h s u := by unfold avg; positivity
  rw [sq,←mul_sub]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) z).trans (mul_le_of_le_one_left
    (abs_nonneg _) d)

theorem low (u : Ready T) (p : 0 < H) (l : s≤R*R) (a : clock H R≤h) :
    (∑ r ∈ range s, B (bad h) h r) ≤ 2*price T R/H + 2*2^s/2^h := by
  classical
  exact (variance (A:=bad h) (filter_subset ..) (by unfold clock at a; omega)).trans
    (sharp u p l a)

theorem linear {ε : ℝ} (e : 0<ε) :
    ∃ a : ℕ, 0<a ∧ ∀ᶠ h : ℕ in atTop, (∑ r ∈ range (h/a), B (bad h) h r) < ε := by
  obtain ⟨T,u⟩ := FuseTime.ready
  obtain ⟨b,q⟩ := exists_nat_gt (4*(K T+307)/ε)
  have v : 0 < K T := by unfold K; positivity
  have p : 0<b := Nat.cast_pos.mp (lt_trans (by positivity) q)
  let a := 4*(b*b+50)
  have c : 2 ≤ a := by unfold a; omega
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul 2
  rw [mul_zero] at t
  obtain ⟨J,w⟩ := eventually_atTop.mp (t.eventually (gt_mem_nhds (half_pos e)))
  refine ⟨a,by omega,?_⟩
  filter_upwards [eventually_ge_atTop ((J+1)*a)] with h d
  let s := h/a
  have j : J+1 ≤ s := (Nat.le_div_iff_mul_le (by omega : 0<a)).mpr d
  let R := s.sqrt+1
  have i : s ≤ R*R := (Nat.lt_succ_sqrt s).le
  have l : R*R ≤ 4*s := by
    unfold R
    nlinarith [Nat.sqrt_le s,show 1 ≤ s by omega]
  have y : s*a ≤ h := Nat.div_mul_le_self h a
  have g : clock (b*R) R ≤ h := by
    apply le_trans _ y
    unfold clock a
    nlinarith only [Nat.mul_le_mul_left (b*b+50) l]
  have z : 0<R := Nat.succ_pos _
  apply (low u (Nat.mul_pos p z) i g).trans_lt
  rw [←add_halves ε]
  apply add_lt_add
  · rw [div_lt_iff₀ (by positivity),Nat.cast_mul]
    have r : (1:ℝ) ≤ R := by exact_mod_cast z
    unfold price
    nlinarith only [mul_lt_mul_of_pos_right ((div_lt_iff₀ e).mp q)
      (Nat.cast_pos.mpr z : (0:ℝ) < R),mul_le_mul_of_nonneg_left r
      (by linarith : 0 ≤ K T+51)]
  have m : s+s ≤ h := by have := Nat.mul_le_mul_left s c; omega
  have f : 2*(2:ℝ)^s/2^h = 2*(1/2:ℝ)^(h-s) := by
    rw [div_pow,one_pow]
    field_simp
    rw [←pow_add,Nat.add_sub_of_le (show s ≤ h by omega)]
  rw [f]
  exact w _ (by omega)

theorem lower (n : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ C : ℕ, 0<C ∧ ∀ᶠ h : ℕ in atTop, 1/(C:ℝ) ≤ FloorEnergy.total h := by
  obtain ⟨C,J,t⟩ := FloorZeroOne.obstruction n
  have q := t J le_rfl
  have p : 0<C := by
    by_contra! e
    rw [show C=0 by omega,zero_mul,zero_mul] at q
    exact (show 0<(2^J:ℕ)^2 by positivity).not_ge q
  refine ⟨C,p,?_⟩
  filter_upwards [eventually_ge_atTop J] with h d
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact le_of_not_gt (fun f => (t h d).not_gt ((FloorEnergy.cut C h).mp f))

open FloorClock in
theorem obstruction (n : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ A C : ℕ, 0<A ∧ 0<C ∧ ∀ᶠ h : ℕ in atTop, ∀ D ≥ limit h,
      1/(C:ℝ) ≤ ∑ r ∈ Ico (h/A) h, B (misses h D) h r := by
  obtain ⟨C,p,t⟩ := lower n
  let ε := 1/(4*(C:ℝ))
  have e : 0<ε := by unfold ε; positivity
  obtain ⟨a,l,q⟩ := linear e
  refine ⟨a,4*C,l,by positivity,?_⟩
  filter_upwards [t,q,FloorBitsGap.uniform e] with h b y z
  intro D d
  have u := (abs_lt.mp (z _ le_rfl 0 h (by omega) le_rfl)).2
  rw [Nat.Ico_zero_eq_range] at u
  have v := (abs_lt.mp (z _ d (h/a) h (Nat.div_le_self ..) le_rfl)).1
  have r := sum_range_add_sum_Ico (B (bad h) h) (Nat.div_le_self h a)
  have w : 1/(C:ℝ) = 4*ε := by unfold ε; ring
  rw [w,FloorEnergy.total] at b
  push_cast
  change ε ≤ _
  linarith only [b,y,u,v,r]

#print axioms low
#print axioms linear
#print axioms obstruction
end
end FloorBitsTail
