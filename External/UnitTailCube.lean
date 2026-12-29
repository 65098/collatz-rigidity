import UnitTail

/-! Finite cubes of positive exponent words and a central block indexed
only by the final sum of exponents. -/
namespace UnitTail
open Finset Filter Topology
noncomputable section

def cube : ℕ → ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | j+1, M => (range M ×ˢ cube j M).image (fun p => (p.1+1) :: p.2)

theorem mem_cube {j M : ℕ} {w : List ℕ} :
    w ∈ cube j M ↔ w.length = j ∧ ∀ a ∈ w, 0 < a ∧ a ≤ M := by
  induction j generalizing w with
  | zero => cases w <;> simp [cube]
  | succ j ih =>
    cases w with
    | nil => simp [cube]
    | cons a w =>
      rw [cube]
      constructor
      · intro h
        obtain ⟨⟨x,u⟩,p,e⟩ := mem_image.mp h
        obtain ⟨l,m⟩ := mem_product.mp p
        obtain ⟨b,c⟩ := ih.mp m
        simp only [List.cons.injEq] at e
        obtain ⟨rfl,rfl⟩ := e
        have := mem_range.mp l
        simp [b,show x+1 ≤ M by omega]
        exact c
      rintro ⟨b,c⟩
      have r := c a (by simp)
      refine mem_image.mpr ⟨(a-1,w),mem_product.mpr ⟨mem_range.mpr ?_,ih.mpr ?_⟩,?_⟩
      · dsimp; omega
      · exact ⟨by simpa using b,fun z hz => c z (List.mem_cons_of_mem _ hz)⟩
      · simp [Nat.sub_add_cancel r.1]

theorem cube_words (j M : ℕ) : words (cube j M) j := by
  intro w hw
  obtain ⟨l,m⟩ := mem_cube.mp hw
  exact ⟨l,fun a ha => (m a ha).1⟩

theorem digit_mass (M : ℕ) :
    (∑ a ∈ range M, (1/2:ℝ)^(a+1)) = 1-(1/2:ℝ)^M := by
  induction M with
  | zero => simp
  | succ M ih => rw [sum_range_succ,ih,pow_succ]; ring

theorem cube_mass (j M : ℕ) :
    (∑ w ∈ cube j M, (1/2:ℝ)^w.sum) = (1-(1/2:ℝ)^M)^j := by
  induction j with
  | zero => simp [cube]
  | succ j ih =>
    rw [cube, sum_image, sum_product, pow_succ' _ j, ←ih, ←digit_mass, sum_mul]
    · apply sum_congr rfl
      intro a _
      rw [mul_sum]
      simp [List.sum_cons,pow_add]
    intro x _ y _ e
    exact Prod.ext (Nat.succ.inj (List.cons.inj e).1) (List.cons.inj e).2

theorem cube_limit (j : ℕ) :
    Tendsto (fun M => ∑ w ∈ cube j M, (1/2:ℝ)^w.sum) atTop (𝓝 1) := by
  simp_rw [cube_mass]
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)
  simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub h).pow j

theorem digit_le {w : List ℕ} {a : ℕ} (h : a ∈ w) : a ≤ w.sum := by
  induction w with
  | nil => simp at h
  | cons b w ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with h|h
    · omega
    · exact (ih h).trans (Nat.le_add_left ..)

def center (j : ℕ) := (cube j (3*j)).filter
  (fun w => 19*j ≤ 10*w.sum ∧ 10*w.sum ≤ 21*j)

theorem mem_center {j : ℕ} {w : List ℕ} :
    w ∈ center j ↔ w.length = j ∧ (∀ a ∈ w, 0 < a) ∧
      19*j ≤ 10*w.sum ∧ 10*w.sum ≤ 21*j := by
  rw [center,mem_filter,mem_cube]
  constructor
  · rintro ⟨⟨l,r⟩,h⟩
    exact ⟨l,fun a ha => (r a ha).1,h⟩
  rintro ⟨l,r,b,c⟩
  exact ⟨⟨l,fun a ha => ⟨r a ha,(digit_le ha).trans (by omega)⟩⟩,b,c⟩

theorem center_words (j : ℕ) : words (center j) j := by
  intro w hw
  obtain ⟨a,b,_⟩ := mem_center.mp hw
  exact ⟨a,b⟩

theorem center_bound (j : ℕ) :
    1 - 2 * (999/1000:ℝ)^j ≤ ∑ w ∈ center j, (1/2:ℝ)^w.sum := by
  rw [sub_le_iff_le_add]
  apply le_of_tendsto (cube_limit j)
  filter_upwards with M
  have bad : words (cube j M \ center j) j := fun w hw =>
    cube_words j M w (mem_sdiff.mp hw).1
  have b := both (B:=0) bad (by
    intro w hw
    obtain ⟨l,r⟩ := bad w hw
    have f := (mem_sdiff.mp hw).2
    rw [mem_center, and_iff_right l, and_iff_right r] at f
    omega)
  rw [pow_zero,mul_one] at b
  have a := sum_le_sum_of_subset_of_nonneg (f:=fun w : List ℕ => (1/2:ℝ)^w.sum)
    (show cube j M ∩ center j ⊆ center j from inter_subset_right)
    (fun _ _ _ => by positivity)
  have z := sum_sdiff (f:=fun w : List ℕ => (1/2:ℝ)^w.sum)
    (show cube j M ∩ center j ⊆ cube j M from inter_subset_left)
  rw [show cube j M \ (cube j M ∩ center j) = cube j M \ center j by ext; simp] at z
  exact z ▸ (add_le_add b a).trans_eq (add_comm ..)

#print axioms mem_cube
#print axioms cube_mass
#print axioms cube_limit
#print axioms mem_center
#print axioms center_bound
end
end UnitTail
