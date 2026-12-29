import FloorTopLaw
import FloorBitsGap
import FloorHalf

namespace FloorTopHalf
open FloorTopLaw FloorForce FloorClock Q3ShellCount Finset GateTest Filter Topology
noncomputable section
variable {h : ℕ} {p : ℝ}

theorem subset (h : ℕ) : bad h ⊆ box h := by
  classical
  exact filter_subset ..

theorem zero (q : Law bad 1 p) : Law bad 0 p := by
  constructor
  · intro i hi
    rw [show i=0 by simpa using hi]
    apply (meanLimit subset q).congr'
    filter_upwards with h
    simpa using mean (subset h) (Nat.zero_le h)
  intro i hi j hj n
  simp at hi hj
  omega

theorem top (q : Law bad 1 p) :
    Tendsto (fun h => FloorBits.B (bad h) h (h-1)) atTop (𝓝 (p*(1-p)/2)) := by
  simpa using level subset (zero q) q

theorem finiteTop (q : Law bad 1 p) {D : ℕ → ℕ} (u : ∀ᶠ h in atTop, limit h ≤ D h) :
    Tendsto (fun h => FloorBits.B (misses h (D h)) h (h-1)) atTop (𝓝 (p*(1-p)/2)) := by
  have t : Tendsto (fun h => FloorBits.B (misses h (D h)) h (h-1) -
      FloorBits.B (bad h) h (h-1)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε e
    filter_upwards [u,FloorBitsGap.uniform e,eventually_ge_atTop 1] with h l v a
    rw [Real.dist_eq,sub_zero]
    have b := v (D h) l (h-1) h (by omega) le_rfl
    rw [show Ico (h-1) h = {h-1} by ext; simp; omega,sum_singleton,sum_singleton] at b
    exact b
  simpa using t.add (top q)

def ratio (h D : ℕ) :=
  (FloorHalf.turns (misses h D) (h-1)).card/(2:ℝ)^(h-1)

def rate (h : ℕ) := ratio h (limit h)

theorem ratioLimit (q : Law bad 1 p) {D : ℕ → ℕ} (u : ∀ᶠ h in atTop, limit h ≤ D h) :
    Tendsto (fun h => ratio h (D h)) atTop (𝓝 (2*p*(1-p))) := by
  have t := (finiteTop q u).const_mul 4
  rw [show 4*(p*(1-p)/2)=2*p*(1-p) by ring] at t
  apply t.congr'
  filter_upwards [eventually_ge_atTop 1] with h l
  have v : misses h (D h) ⊆ box (h-1+1) := by
    rw [Nat.sub_add_cancel l]
    exact filter_subset ..
  have y := FloorHalf.count v
  rw [Nat.sub_add_cancel l] at y
  rw [ratio,y]
  ring

theorem rateLimit (q : Law bad 1 p) :
    Tendsto rate atTop (𝓝 (2*p*(1-p))) :=
  ratioLimit (D:=limit) q (Eventually.of_forall fun _ => le_rfl)

theorem interior (q : Law bad 1 p) (n : ∃ x, 0<x ∧ ¬Converges x) : 0<p ∧ p<1 := by
  classical
  obtain ⟨c,L,w⟩ := BoundaryDensity.both n
  have d : ∀ᶠ h in atTop, 1 ≤ (c:ℝ)*((bad h).card/(2:ℝ)^h) ∧
      1 ≤ (c:ℝ)*(1-(bad h).card/(2:ℝ)^h) := by
    filter_upwards [eventually_ge_atTop L] with h l
    obtain ⟨g,b⟩ := w (2^h) (l.trans Nat.lt_two_pow_self.le)
    rw [FloorZeroOne.tally_card Converges h] at g
    rw [FloorZeroOne.tally_card (fun x => ¬Converges x) h] at b
    have f : ((box h).filter Converges).card + (bad h).card = 2^h :=
      (card_filter_add_card_filter_not Converges).trans (FloorZeroOne.size h)
    have t : (2:ℝ)^h ≤ c*((box h).filter Converges).card := by exact_mod_cast g
    have u : (2:ℝ)^h ≤ c*(bad h).card := by exact_mod_cast b
    have z : (2:ℝ)^h = ((box h).filter Converges).card + ((bad h).card:ℝ) := by
      exact_mod_cast f.symm
    constructor
    · rw [←mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
      exact u
    field_simp
    linarith only [t,congrArg ((c:ℝ) * ·) z]
  have v := meanLimit subset q
  have u := ge_of_tendsto (v.const_mul (c:ℝ)) (d.mono fun _ g => g.1)
  have y := ge_of_tendsto ((v.const_sub 1).const_mul (c:ℝ)) (d.mono fun _ g => g.2)
  constructor
  · by_contra! e
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) c) e]
  · by_contra! e
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) c) (sub_nonpos.mpr e)]

theorem absent (q : Law bad 1 p) (g : ∀ x, 0<x → Converges x) : p=0 := by
  classical
  apply tendsto_nhds_unique (meanLimit subset q)
  apply tendsto_const_nhds.congr'
  filter_upwards with h
  have e : bad h = ∅ := eq_empty_of_forall_notMem (by
    intro x hx
    obtain ⟨m,t⟩ := mem_filter.mp hx
    exact t (g _ ((Nat.two_pow_pos _).trans_le (mem_Ico.mp m).1)))
  simp [e]

theorem criterion (q : Law bad 1 p) :
    liminf rate atTop = 0 ↔ ∀ x, 0<x → Converges x := by
  rw [(rateLimit q).liminf_eq]
  constructor
  · intro e x a
    by_contra z
    obtain ⟨u,v⟩ := interior q ⟨x,a,z⟩
    exact (mul_pos (mul_pos (by norm_num : (0:ℝ)<2) u) (sub_pos.mpr v)).ne' e
  intro g
  simp [absent q g]

#print axioms rateLimit
#print axioms interior
#print axioms criterion
end
end FloorTopHalf
