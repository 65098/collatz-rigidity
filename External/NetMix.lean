import NetAverage
namespace NetMix
open Finset Classical CrossScale NetAverage StreamPush StreamClock StreamEdge StreamRare
open Filter Topology SyracuseSmooth
noncomputable section
variable {P : ℕ → Prop} {S : Finset ℕ} {n b m : ℕ}

theorem diff (p : 1≤m) (w : 8*m ≤ b) (g : S ⊆ shell b) :
    ∑ x ∈ S, |mass x - localMass m x| ≤ 4*err m := by
  let s := b/4+2
  have e : 3^s ≤ 2^(b+1) := by
    apply (Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) s).trans
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by unfold s;omega)
  have h := StreamMix.compare e (fun x v => (mem_Ico.mp (g v)).2.le) p (by unfold s;omega)
  have f (x) (v : x ∈ S) : |mass x-localMass m x| ≤ |rho s x-rho m x|/(2:ℝ)^b := by
    have u : depth x=s := by rw [depth,band,logarithm (g v)]
    rw [localMass,mass,u,←sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) x)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by exact_mod_cast (mem_Ico.mp (g v)).1)
  apply (sum_le_sum f).trans
  rw [←sum_div,div_le_iff₀ (by positivity)]
  rw [pow_succ] at h
  linarith only [h]

theorem coarse (p : 1≤m) (v : 2^(8*m) ≤ n) (u : S ⊆ Ico n (6*n)) :
    |amount S - ∑ x ∈ S, localMass m x| ≤ 16*err m := by
  have r := (Nat.two_pow_pos _).trans_le v
  let B := Icc n.log2 (n.log2+3)
  have f (x) (a : x ∈ S) : x.log2 ∈ B := by
    obtain ⟨l,y⟩ := mem_Ico.mp (u a)
    have j := r.trans_le l
    have z : x < 2^(n.log2+1+3) := by
      rw [pow_add]
      have : n < 2^(n.log2+1) := Nat.lt_log2_self
      omega
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp ((Nat.log2_self_le j.ne').trans_lt z)
    exact mem_Icc.mpr ⟨(Nat.le_log2 j.ne').mpr ((Nat.log2_self_le r.ne').trans l),by omega⟩
  rw [amount,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  rw [←sum_fiberwise_of_maps_to (g:=Nat.log2) (t:=B) f]
  apply le_trans (b:=∑ _i ∈ B, 4*err m)
  · apply sum_le_sum
    intro i a
    apply diff p (((Nat.le_log2 r.ne').mpr v).trans (mem_Icc.mp a).1)
    intro x t
    obtain ⟨q,l⟩ := mem_filter.mp t
    rw [←l]
    exact row (r.trans_le (mem_Ico.mp (u q)).1)
  rw [sum_const,nsmul_eq_mul,show B.card=4 by unfold B;rw [Nat.card_Icc];omega]
  norm_num
  exact le_of_eq (by ring)

theorem half {a b p : ℕ} (h : ∀ x, P (T x) ↔ P x)
    (i : p ≤ 1) (j : 1 ≤ a) (l : a ≤ b) (r : b ≤ 6) :
    Tendsto (fun n : ℕ => amount (side P p (a*n) (b*n)) -
      H P (a*n) (b*n)/2) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε v
  have d := StreamCost.paid.tendsto_atTop_zero
  obtain ⟨m,y,z⟩ := ((eventually_ge_atTop 1).and (d.eventually_lt_const (half_pos v))).exists
  have e : 16*err m < ε/2 := by
    unfold StreamCost.price at z
    linarith only [z,show 0 ≤ err m by unfold err C;positivity,
      show 0 ≤ (3/16:ℝ)^m by positivity]
  have g := average h (NetPeriod.fixed m i) j l r
  filter_upwards [Metric.tendsto_nhds.mp g (ε/2) (half_pos v),eventually_ge_atTop (2^(8*m))] with n q w
  rw [Real.dist_eq,sub_zero] at q ⊢
  have c : side P p (a*n) (b*n) ⊆ Ico n (6*n) := by
    intro x t
    obtain ⟨s,k⟩ := mem_Ico.mp (mem_filter.mp t).1
    exact mem_Ico.mpr ⟨le_trans (by simpa using Nat.mul_le_mul_right n j) s,
      k.trans_le (Nat.mul_le_mul_right n r)⟩
  exact (abs_sub_le _ (∑ x ∈ side P p (a*n) (b*n), localMass m x) _).trans_lt
    ((add_lt_add ((coarse y w c).trans_lt e) q).trans_eq (add_halves ε))
#print axioms half
end
end NetMix
