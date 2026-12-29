import PlasmaEnvelope
import EntryAntichainRank

namespace PlasmaRank
open Finset Filter Topology CrossScale
open ShellRankLimit (witness)
noncomputable section
variable {L k : ℕ} {D ε : ℝ}

def beta := σ*(σ/2)^10
def major (L : ℕ) (D : ℝ) (k : ℕ) := 2*(D*(2*σ^(k+1)))*(2*(price L D*(σ/2)^k))^10

theorem decay (L : ℕ) (D : ℝ) : Tendsto (major L D) atTop (𝓝 0) := by
  have p := one
  have t : beta < 1 := by
    rw [beta,div_pow,←mul_div_assoc,←pow_succ',div_lt_one (by positivity)]
    exact sharp
  have u := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by unfold beta; positivity : 0 ≤ beta) t).const_mul (4*D*σ*(2*price L D)^10)
  rw [mul_zero] at u
  apply u.congr'
  filter_upwards with j
  simp only [major,beta,mul_pow,pow_succ σ j,←pow_mul]
  ring

theorem bracket (d : 0<D) {R : ℝ} (a : 2*(D*(2*σ^k)) ≤ R) :
    ∃ j ≥ k, 2*(D*(2*σ^j)) ≤ R ∧ R < 2*(D*(2*σ^(j+1))) := by
  classical
  have b : ∃ n, k ≤ n ∧ R < 2*(D*(2*σ^n)) := by
    have u := tendsto_pow_atTop_atTop_of_one_lt one
    obtain ⟨n,g,e⟩ := ((eventually_ge_atTop k).and
      (u.eventually (eventually_gt_atTop (R/(4*D))))).exists
    exact ⟨n,g,by linarith [(div_lt_iff₀ (by positivity : 0 < 4*D)).mp e]⟩
  obtain ⟨p,q⟩ := Nat.find_spec b
  have t : k < Nat.find b := p.lt_of_ne (fun e => q.not_ge (by rwa [←e]))
  refine ⟨Nat.find b-1,by omega,le_of_not_gt (fun h =>
    Nat.find_min b (by omega : Nat.find b-1 < Nat.find b) ⟨by omega,h⟩),?_⟩
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find b)]


theorem fromEnvelope (l : 0<L) (d : 0<D) (c : Envelope L D) (e : 0<ε) :
    ∃ N : ℕ, ∀ {x : ℕ} {I : Finset ℕ} {m : ℝ}, N≤I.card → 0<x →
      Function.Injective (run x) → 0≤m → witness x I m →
      (I.card:ℝ)^11*m^10 < ε := by
  obtain ⟨M,t⟩ := eventually_atTop.mp ((decay L D).eventually (gt_mem_nhds e))
  obtain ⟨N,y⟩ := exists_nat_gt (2*(D*(2*σ^M)))
  refine ⟨N,?_⟩
  intro x I m r o g p w
  obtain ⟨j,u,a,b⟩ := bracket d (y.le.trans (Nat.cast_le.mpr r))
  have v := pay l d c o g p w a
  apply lt_of_le_of_lt _ (t j u)
  have q := one
  rw [major,show (I.card:ℝ)^11*m^10 = I.card*((I.card:ℝ)*m)^10 by
    rw [mul_pow,←mul_assoc,←pow_succ']]
  exact mul_le_mul b.le (pow_le_pow_left₀ (by positivity) v _) (by positivity) (by positivity)

theorem finite (a : Distinct) (e : 0<ε) :
    ∃ N : ℕ, ∀ {x : ℕ} {I : Finset ℕ} {m : ℝ}, N≤I.card → 0<x →
      Function.Injective (run x) → 0≤m → witness x I m →
      (I.card:ℝ)^11*m^10 < ε := by
  obtain ⟨L,l,D,d,c⟩ := bound a
  exact fromEnvelope (L:=L) (by omega) d c e

theorem finiteLimit (b : Distinct) (x : ℕ → ℕ) (I : ℕ → Finset ℕ) (m : ℕ → ℝ)
    (r : Tendsto (fun n => (I n).card) atTop atTop)
    (o : ∀ n, 0<x n) (g : ∀ n, Function.Injective (run (x n)))
    (p : ∀ n, 0≤m n) (w : ∀ n, witness (x n) (I n) (m n)) :
    Tendsto (fun n => ((I n).card:ℝ)^11*(m n)^10) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨N,t⟩ := finite b e
  filter_upwards [r.eventually (eventually_ge_atTop N)] with n a
  have := p n
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  exact t a (o n) (g n) (p n) (w n)


open EntryAntichainRank (scale scale_pos rows common)

theorem antichain (u : Distinct) (e : 0 < ε) :
    ∃ N : ℕ, ∀ {x : ℕ} {I : Finset ℕ} {a : ℝ}, N ≤ I.card → x%2=1 →
      Function.Injective (run x) → 0 ≤ a → rows x I a →
      (I.card:ℝ)^11 * a^10 < ε := by
  obtain ⟨N, h⟩ := finite u (mul_pos e (pow_pos scale_pos 10))
  refine ⟨N, ?_⟩
  intro x I a r o g p b
  obtain ⟨m,t⟩ := (common o g b).exists
  have v := h r (by omega : 0<x) g (mul_nonneg scale_pos.le p) (EntryAntichainRank.witness t)
  rw [mul_comm scale,mul_pow,←mul_assoc] at v
  exact lt_of_mul_lt_mul_right v (pow_pos scale_pos 10).le

theorem antichainLimit (b : Distinct) (x : ℕ → ℕ) (I : ℕ → Finset ℕ) (a : ℕ → ℝ)
    (r : Tendsto (fun n => (I n).card) atTop atTop)
    (o : ∀ n, x n%2=1) (g : ∀ n, Function.Injective (run (x n)))
    (p : ∀ n, 0≤a n) (w : ∀ n, rows (x n) (I n) (a n)) :
    Tendsto (fun n => ((I n).card:ℝ)^11*(a n)^10) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨N,t⟩ := antichain b e
  filter_upwards [r.eventually (eventually_ge_atTop N)] with n u
  have := p n
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  exact t u (o n) (g n) (p n) (w n)


#print axioms antichainLimit
#print axioms fromEnvelope
#print axioms finiteLimit
end
end PlasmaRank
