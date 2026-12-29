import ScaleCount
namespace ScaleRatio
open Filter Topology
noncomputable section

def good (x : ℕ) := ∃ i j : ℕ, x=2^i*3^j
def b (i : ℕ) := (3^i:ℕ).log2
def r (i : ℕ) := (3:ℝ)^i / 2^(b i)

theorem pos {x : ℕ} (h : good x) : 0 < x := by
  obtain ⟨i,j,rfl⟩ := h
  positivity

theorem bounded (i : ℕ) : r i ∈ Set.Icc (1:ℝ) 2 := by
  unfold r
  rw [Set.mem_Icc,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity),one_mul,mul_comm (2:ℝ)]
  have a : 3^i < 2^(b i)*2 := by rw [←pow_succ];exact Nat.lt_log2_self
  exact ⟨by exact_mod_cast (show 2^(b i) ≤ 3^i from Nat.log2_self_le (by positivity)),by exact_mod_cast a.le⟩

theorem distinct {i j : ℕ} (h : i < j) : r i ≠ r j := by
  intro e
  unfold r at e
  rw [div_eq_div_iff (by positivity) (by positivity)] at e
  have f : 3^i*2^(b j)=3^j*2^(b i) := by exact_mod_cast e
  have a : 3^j ∣ 3^i*2^(b j) := by rw [f];exact dvd_mul_right _ _
  have c := Nat.Coprime.pow j (b j) (by decide : Nat.Coprime 3 2)
  exact (Nat.pow_lt_pow_right (by decide : 1<3) h).not_ge
    (Nat.le_of_dvd (by positivity) (c.dvd_of_dvd_mul_right a))

theorem near {ε : ℝ} (p : 0<ε) :
    ∃ x y : ℕ, good x ∧ good y ∧ 1 < (x:ℝ)/y ∧ (x:ℝ)/y < 1+ε := by
  obtain ⟨a,_,φ,g,h⟩ := isCompact_Icc.tendsto_subseq bounded
  obtain ⟨n,u⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp h _ (half_pos p))
  have d : dist (r (φ n)) (r (φ (n+1))) < ε :=
    (dist_triangle_right _ _ a).trans_lt ((add_lt_add (u _ le_rfl) (u _ (Nat.le_succ n))).trans_eq
      (add_halves ε))
  rw [Real.dist_eq,abs_sub_lt_iff] at d
  have w (i j : ℕ) (l : r j < r i) (v : r i - r j < ε) :
      1 < (↑(2^(b j)*3^i:ℕ):ℝ) / ↑(2^(b i)*3^j:ℕ) ∧
      (↑(2^(b j)*3^i:ℕ):ℝ) / ↑(2^(b i)*3^j:ℕ) < 1+ε := by
    have e : (↑(2^(b j)*3^i:ℕ):ℝ) / ↑(2^(b i)*3^j:ℕ) = r i / r j := by
      unfold r;push_cast;field_simp
    rw [e,lt_div_iff₀ (by linarith [(bounded j).1] : 0<r j),div_lt_iff₀ (by linarith [(bounded j).1])]
    constructor
    · simpa using l
    linarith only [mul_le_mul_of_nonneg_left (bounded j).1 p.le,v]
  rcases lt_or_gt_of_ne (distinct (g (Nat.lt_succ_self n))) with l|l
  · exact ⟨_,_,⟨_,_,rfl⟩,⟨_,_,rfl⟩,w _ _ l d.2⟩
  exact ⟨_,_,⟨_,_,rfl⟩,⟨_,_,rfl⟩,w _ _ l d.1⟩

theorem powers {x : ℕ} (h : good x) (m : ℕ) : good (x^m) := by
  obtain ⟨i,j,rfl⟩ := h
  exact ⟨i*m,j*m,by rw [mul_pow,pow_mul,pow_mul]⟩

theorem approx {ε : ℝ} (p : 0<ε) {k : ℕ} (w : 1 ≤ k) :
    ∃ x y : ℕ, good x ∧ good y ∧ x ≤ k*y ∧ ↑(k*y-x:ℕ) ≤ ε*(x:ℝ) := by
  obtain ⟨x,y,a,b,l,u⟩ := near p
  have q := pos b
  obtain ⟨m,v,t⟩ := exists_nat_pow_near (by exact_mod_cast w : (1:ℝ) ≤ k) l
  rw [div_pow,div_le_iff₀ (by positivity)] at v
  have g : x^m ≤ k*y^m := by exact_mod_cast v
  refine ⟨_,_,powers a m,powers b m,g,?_⟩
  rw [pow_succ] at t
  have s := t.trans (mul_lt_mul_of_pos_left u (by positivity))
  rw [div_pow,div_mul_eq_mul_div,lt_div_iff₀ (by positivity)] at s
  rw [Nat.cast_sub g];push_cast
  linarith only [s]
#print axioms approx
end
end ScaleRatio
