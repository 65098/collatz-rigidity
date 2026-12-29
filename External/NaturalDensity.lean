import Density
import Proofs.PeriodicApprox

namespace UnitDensity
open Filter Topology PeriodicApprox PrimitiveRoots PrimitiveTail
noncomputable section

def ratio (n : ℕ) : ℝ := (tally MinimalUnit n : ℝ) / n
def approx (k : ℕ) : ℝ := (numerator k : ℝ) / period k
def errorTerm (k : ℕ) : ℝ := (err k : ℝ) / 20^k

theorem arithmetic (p n t u m e a b : ℝ) (hp : 0<p) (hn : 0<n) (ht : 0<t)
    (he : 0≤e) (hb : 0≤b)
    (h : p*u ≤ n*a+p*p) (g : n*a ≤ p*u+p*p)
    (r : m≤u) (w : t*u≤t*m+e*n+t*b) :
    |m/n-a/p| ≤ e/t+(p+b)/n := by
  have q : m/n≤u/n := by gcongr
  have v : u/n ≤ m/n+e/t+b/n := by
    field_simp
    linarith
  have s : u/n ≤ a/p+p/n := by
    field_simp
    linarith
  have y : a/p ≤ u/n+p/n := by
    field_simp
    linarith
  rw [add_div]
  have i : 0≤e/t := div_nonneg he ht.le
  have j : 0≤b/n := div_nonneg hb hn.le
  rw [abs_le]
  constructor <;> linarith

theorem approximation (k n : ℕ) (h : 2^(9*k)≤n) :
    |ratio n - approx k| ≤ errorTerm k + ((period k : ℝ)+offset k)/n := by
  have hn : 0<n := lt_of_lt_of_le (Nat.pow_pos (by decide)) h
  have hp : 0<period k := Nat.pow_pos (by decide)
  obtain ⟨u,v⟩ := boundary k n
  apply arithmetic _ _ _ (tally (ShortPass (9*k)) n) _ _ _ _ (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity)
  · exact_mod_cast u
  · exact_mod_cast v
  · exact_mod_cast contained k n
  · exact_mod_cast gap k n h

theorem vanishes : Tendsto errorTerm atTop (𝓝 0) := by
  have a : (0:ℝ)≤19/20 := by norm_num
  have b : (19:ℝ)/20<1 := by norm_num
  have g := (tendsto_self_mul_const_pow_of_lt_one a b).const_mul 396
  have u := (tendsto_pow_atTop_nhds_zero_of_lt_one a b).const_mul 44
  have h := g.add u
  simp only [mul_zero,add_zero] at h
  refine h.congr' (Eventually.of_forall ?_)
  intro k
  simp only [errorTerm,err, Nat.cast_mul,Nat.cast_add,Nat.cast_one, Nat.cast_pow,
    Nat.cast_ofNat,div_pow]
  ring

theorem ratioCauchy : CauchySeq ratio := by
  apply Metric.cauchySeq_iff.mpr
  intro ε pos
  obtain ⟨k,hk⟩ := (vanishes.eventually (gt_mem_nhds (show 0 < ε/4 by positivity))).exists
  have z := tendsto_const_div_atTop_nhds_zero_nat ((period k : ℝ)+offset k)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (z.eventually
    (gt_mem_nhds (show 0 < ε/4 by positivity)))
  have near (n : ℕ) (p : max (2^(9*k)) N ≤ n) : dist (ratio n) (approx k)<ε/2 := by
    rw [Real.dist_eq]
    apply lt_of_le_of_lt (approximation k n (le_of_max_le_left p))
    have t := hN n (le_of_max_le_right p)
    change errorTerm k < ε/4 at hk
    change ((period k : ℝ)+offset k)/n < ε/4 at t
    linarith
  refine ⟨max (2^(9*k)) N,?_⟩
  intro m hm n hn
  apply lt_of_le_of_lt (dist_triangle_right (ratio m) (ratio n) (approx k))
  linarith [near m hm,near n hn]

theorem existsDensity :
    ∃ p : ℝ, 1/600 ≤ p ∧ Tendsto ratio atTop (𝓝 p) ∧
      (∀ k, |p-approx k| ≤ errorTerm k) ∧ Tendsto approx atTop (𝓝 p) := by
  obtain ⟨p,lim⟩ := cauchySeq_tendsto_of_complete ratioCauchy
  have b (k : ℕ) : |p-approx k|≤errorTerm k := by
    have u := (lim.sub_const (approx k)).abs
    have v := (tendsto_const_div_atTop_nhds_zero_nat ((period k : ℝ)+offset k)).const_add
      (errorTerm k)
    rw [add_zero] at v
    exact le_of_tendsto_of_tendsto u v (eventually_atTop.2 ⟨2^(9*k),approximation k⟩)
  refine ⟨p,?_,lim,b,?_⟩
  · have q : Tendsto (fun d : ℕ => 2^d : ℕ → ℕ) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by decide)
    apply ge_of_tendsto (lim.comp q)
    filter_upwards [eventually_ge_atTop 216] with d hd
    change (1:ℝ)/600 ≤ (tally MinimalUnit (2^d) : ℝ) / (↑(2^d : ℕ) : ℝ)
    rw [div_le_div_iff₀ (by norm_num) (by positivity),one_mul,mul_comm]
    exact_mod_cast explicitBound d hd
  · apply Metric.tendsto_atTop.mpr
    intro ε h
    obtain ⟨m,t⟩ := eventually_atTop.1 (vanishes.eventually (gt_mem_nhds h))
    refine ⟨m,?_⟩
    intro k g
    rw [dist_comm,Real.dist_eq]
    exact lt_of_le_of_lt (b k) (t k g)

end
end UnitDensity
