import DensityTargets

/- The external local odd count is a hypothesis. No Banthia module is imported. -/
namespace LocalDensityGain
open Finset Classical GateTest CollatzResearch Filter
noncomputable section

def good (N : ℕ) := (range N).filter fun x => 0 < x ∧ Converges x
def odds (N : ℕ) := (good N).filter fun x => x%2 = 1
def slice (N : ℕ) := (odds N).filter fun x => N < 3*x

def Input (D : ℕ) := ∀ N : ℕ, N / D ≤ (slice N).card

theorem oddSplit (N : ℕ) : (odds (N/3)).card + (slice N).card ≤ (odds N).card := by
  have sub : odds (N/3) ⊆ odds N := by
    intro x h
    simp only [odds,good,mem_filter,mem_range] at *
    exact ⟨⟨by omega,h.1.2⟩,h.2⟩
  have ds : Disjoint (odds (N/3)) (slice N) := by
    apply disjoint_left.mpr
    intro x h g
    have := mem_range.mp (mem_filter.mp (mem_filter.mp h).1).1
    have := (mem_filter.mp g).2
    omega
  rw [←card_union_of_disjoint ds]
  exact card_le_card (union_subset sub (filter_subset ..))

theorem splitGood (N : ℕ) : (good (N/2)).card + (odds N).card ≤ (good N).card := by
  let s := (good (N/2)).image fun x => 2*x
  have sub : s ⊆ good N := by
    intro y h
    obtain ⟨x,p,rfl⟩ := mem_image.mp h
    simp only [good,mem_filter,mem_range] at *
    obtain ⟨a,b,t,e⟩ := p
    refine ⟨by omega,by omega,1+t,?_⟩
    rw [Clock24.shifted,show CrossScale.run (2*x) 1 = x by
      simp [CrossScale.run,CrossScale.T]]
    exact e
  have ds : Disjoint s (odds N) := by
    apply disjoint_left.mpr
    intro y h g
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    have := (mem_filter.mp g).2
    omega
  have eq : s.card = (good (N/2)).card :=
    card_image_of_injective _ (fun x y e => by omega)
  rw [←eq,←card_union_of_disjoint ds]
  exact card_le_card (union_subset sub (filter_subset ..))

theorem complement (N : ℕ) : (good N).card + badPrefix N ≤ N := by
  rw [←CollatzDensity.countPrefix]
  unfold CollatzPredecessorDensity.countBelow Erdos1135.Terras.natCount
  rw [Nat.count_eq_card_filter_range]
  apply le_trans _ (card_range N).le
  rw [←card_union_of_disjoint]
  · exact card_le_card (union_subset (filter_subset ..) (filter_subset ..))
  · apply disjoint_left.mpr
    intro x h q
    exact ((CollatzDensity.badMember x).mp (mem_filter.mp q).2).2 (mem_filter.mp h).2.2

variable {D : ℕ}
theorem oddBound (p : 0 < D) (input : Input D) {c : ℝ} (hc : 0 ≤ c) (u : 2*c < 3) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, c*N ≤ (D:ℝ)*(odds N).card + K := by
  let T := (3*(D:ℝ)+2*c)/(3-2*c)
  have t : 0 ≤ T := div_nonneg (by positivity) (by linarith)
  refine ⟨c*T,by positivity,?_⟩
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases a : (N:ℝ) ≤ T
    · exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left a hc)
    have nn : 0 < N := by exact_mod_cast t.trans_lt (lt_of_not_ge a)
    have e := ih (N/3) (by omega)
    have room := (div_lt_iff₀ (by linarith : 0 < 3-2*c)).mp (lt_of_not_ge a)
    have lo : (N:ℝ) ≤ 3*((N/3:ℕ):ℝ)+2 := by exact_mod_cast (show N ≤ 3*(N/3)+2 by omega)
    have y : N ≤ D*(slice N).card + D := by
      have := Nat.mod_add_div N D
      have := Nat.mod_lt N p
      have := Nat.mul_le_mul_left D (input N)
      omega
    have z : (N:ℝ) ≤ D*(slice N).card + (D:ℝ) := by exact_mod_cast y
    have f : ((odds (N/3)).card:ℝ)+(slice N).card ≤ (odds N).card := by exact_mod_cast oddSplit N
    linarith only [e,room,z,mul_le_mul_of_nonneg_left lo hc,
      mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α:=ℝ) D)]

theorem prefixBound (p : 0 < D) (input : Input D) {r : ℝ} (hr : 0 ≤ r) (u : r < 3) :
    ∃ K : ℝ, ∀ N : ℕ, r*N ≤ (D:ℝ)*(good N).card + K := by
  let c := (r+3)/4
  obtain ⟨J,j,h⟩ := oddBound p input (by unfold c;positivity : 0 ≤ c) (by unfold c;linarith)
  let T := (2*J+r)/(2*c-r)
  have d : 0 < 2*c-r := by unfold c;linarith
  have t : 0 ≤ T := div_nonneg (by positivity) d.le
  refine ⟨r*T,?_⟩
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases a : (N:ℝ) ≤ T
    · exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left a hr)
    have nn : 0 < N := by exact_mod_cast t.trans_lt (lt_of_not_ge a)
    have e := ih (N/2) (by omega)
    have room := (div_lt_iff₀ d).mp (lt_of_not_ge a)
    have lo : (N:ℝ) ≤ 2*((N/2:ℕ):ℝ)+1 := by exact_mod_cast (show N ≤ 2*(N/2)+1 by omega)
    have f : ((good (N/2)).card:ℝ)+(odds N).card ≤ (good N).card := by exact_mod_cast splitGood N
    linarith only [e,room,h N,mul_le_mul_of_nonneg_left lo hr,
      mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α:=ℝ) D)]

/-- The upper natural density is at most 1 - 3/D, in eventual epsilon form. -/
theorem upper (p : 0 < D) (input : Input D) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (badPrefix N:ℝ)/N < 1 - 3/(D:ℝ) + ε := by
  have d : 0 < (D:ℝ) := by exact_mod_cast p
  let r := max 0 (3-ε*D/2)
  have g : 0 < r-3+ε*D := by
    have a := le_max_right (0:ℝ) (3-ε*D/2)
    unfold r
    linarith [mul_pos pos d]
  obtain ⟨K,h⟩ := prefixBound p input (le_max_left _ _ : 0 ≤ r)
    (max_lt (by norm_num) (by linarith [mul_pos pos d]))
  obtain ⟨M,m⟩ := exists_nat_gt (K/(r-3+ε*D))
  filter_upwards [eventually_gt_atTop M] with N n
  have b : (0:ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt n
  have l := (div_lt_iff₀ g).mp (m.trans (Nat.cast_lt.mpr n))
  have f : ((good N).card:ℝ)+badPrefix N ≤ N := by exact_mod_cast complement N
  apply (div_lt_iff₀ b).mpr
  field_simp
  linarith only [l,h N,mul_le_mul_of_nonneg_left f d.le]

#print axioms upper
end
end LocalDensityGain
