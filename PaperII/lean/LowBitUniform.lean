import TransferHigh
import Q1SyncWindow

/-! Fixed binary moduli on the incidence-weighted trees of Paper II, §4. -/
noncomputable section
namespace PaperII.LowBits
open Finset RankAudit RankAudit.Clock Q2Audit Q3Transfer Filter Topology

/-- Canonical odd representatives modulo twice m. -/
def residues (m : ℕ) : Finset ℕ := (range m).image (fun i => 2*i+1)

theorem card_residues (m : ℕ) : (residues m).card = m := by
  rw [residues, card_image_of_injective, card_range]
  intro i j h
  dsimp at h
  omega

theorem mem_residues {m x : ℕ} (hm : 0 < m) (hx : x % 2 = 1) :
    x % (2*m) ∈ residues m := by
  have a := Nat.mod_lt x (by omega : 0 < 2*m)
  have b : x % (2*m) % 2 = 1 := by
    rw [Nat.mod_mod_of_dvd x (dvd_mul_right 2 m), hx]
  exact mem_image.mpr ⟨x % (2*m) / 2, mem_range.mpr (by omega), by omega⟩

private theorem two_sides {m a b c d n j : ℕ} (hm : 0 < m)
    (ab : a+b=m) (cd : c+d=n)
    (u : m*c ≤ n*a + m*(m*j)) (v : m*d ≤ n*b + m*(m*j)) :
    |(c:ℝ) - n * ((a:ℝ)/m)| ≤ m*(j:ℝ) := by
  have hm' : (0:ℝ) < m := by positivity
  have U : (m:ℝ)*c ≤ n*(a:ℝ) + m*(m*(j:ℝ)) := by exact_mod_cast u
  have V : (m:ℝ)*d ≤ n*(b:ℝ) + m*(m*(j:ℝ)) := by exact_mod_cast v
  have C : (n:ℝ)*(a+b:ℝ) = n*(m:ℝ) := by rw [← Nat.cast_add,ab]
  have D : (m:ℝ)*(c+d:ℝ) = m*(n:ℝ) := by rw [← Nat.cast_add,cd]
  rw [← mul_div_assoc, ← div_mul_cancel₀ (c:ℝ) hm'.ne', div_mul_eq_mul_div, ← sub_div]
  rw [abs_div,abs_of_pos hm',div_le_iff₀ hm',abs_le]
  constructor <;> linarith only [U,V,C,D]

theorem row_bound (T P : Finset ℕ) {m : ℕ} (hm : 0 < m)
    (odd : ∀ x ∈ T, x % 2 = 1) :
    |((T.filter fun x => x % (2*m) ∈ P).card : ℝ) -
      T.card * (((residues m ∩ P).card : ℝ) / m)| ≤
      m * ((breaks T).card : ℝ) := by
  let A := residues m ∩ P
  let B := residues m \ A
  have a : (T.filter fun x => x % (2*m) ∈ A) =
      (T.filter fun x => x % (2*m) ∈ P) := by
    apply filter_congr
    intro x hx
    simp [A, mem_residues hm (odd x hx)]
  have b : (T.filter fun x => x % (2*m) ∈ B) =
      (T.filter fun x => x % (2*m) ∉ P) := by
    apply filter_congr
    intro x hx
    simp [B, A, mem_residues hm (odd x hx)]
  have c : A.card + B.card = m := by
    rw [add_comm, show B = residues m \ A from rfl, card_sdiff_add_card_eq_card (inter_subset_left), card_residues]
  have u := Q1Sync.shift_bound T A m
  have v := Q1Sync.shift_bound T B m
  rw [a] at u
  rw [b] at v
  exact two_sides hm c (card_filter_add_card_filter_not (s := T)
    (fun x => x % (2*m) ∈ P)) u v

/-- Fraction of the odd residue classes modulo 2^t selected by P. -/
def density (t : ℕ) (P : Finset ℕ) : ℝ :=
  ((residues (2^(t-1)) ∩ P).card : ℝ) / (↑(2^(t-1) : ℕ) : ℝ)

/-- Count only rows whose targets belong to S. -/
def freq (w : Window) (S : Finset ℕ) (t : ℕ) (P : Finset ℕ) : ℝ :=
  (∑ y ∈ S, ∑ x ∈ w.rows y, hits t P x) / ∑ y ∈ S, w.n y

/-- Whole rows may be selected adversarially. The cost is inversely
proportional to the selected fraction of all incidences. -/
theorem selected_bound (Y X b d t : ℕ) (P S : Finset ℕ) (ht : 1 ≤ t)
    {δ : ℝ} (hd : 0 < δ) (pos : 0 < (shell Y X b d).mass)
    (sub : S ⊆ (shell Y X b d).targets)
    (large : δ * (shell Y X b d).mass ≤ ∑ y ∈ S, (shell Y X b d).n y) :
    |freq (shell Y X b d) S t P - density t P| ≤
      (↑(2^(t-1) : ℕ) : ℝ) * (shell Y X b d).breakCost / δ := by
  let m := 2^(t-1)
  have hm : 0 < m := by unfold m; positivity
  have hpow : 2^t = 2*m := by
    unfold m
    rw [← pow_succ', Nat.sub_add_cancel ht]
  let w := shell Y X b d
  let f := fun y => ∑ x ∈ w.rows y, Q3Transfer.hits t P x
  let g := fun y => ((breaks (w.rows y)).card : ℝ)
  have row (y : ℕ) : |f y - w.n y * density t P| ≤ (m:ℝ) * g y := by
    have h : ∀ x ∈ w.rows y, x%2=1 := fun _ hx => (mem_tree.mp hx).2.1
    have eq : f y = ((w.rows y).filter fun x => x%(2*m) ∈ P).card := by
      rw [card_filter]
      simp only [f, Q3Transfer.hits, hpow, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [eq]
    exact row_bound (w.rows y) P hm h
  let M := ∑ y ∈ S, w.n y
  have hp : 0 < M := (mul_pos hd pos).trans_le large
  have hsum : (∑ y ∈ S, g y) ≤ ∑ y ∈ w.targets, g y :=
    sum_le_sum_of_subset_of_nonneg sub (fun y _ _ => Nat.cast_nonneg _)
  change |(∑ y ∈ S, f y) / M - density t P| ≤
    (m:ℝ) * ((∑ y ∈ w.targets, g y) / w.mass) / δ
  have eq : (∑ y ∈ S, w.n y * density t P) = M * density t P := by
    rw [← sum_mul]
  rw [div_sub' hp.ne', abs_div, abs_of_pos hp, ← eq, ← sum_sub_distrib,
    ← mul_div_assoc, ← div_mul_eq_div_div, mul_comm w.mass δ]
  apply le_trans (div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hd pos) large)
  apply div_le_div_of_nonneg_right _ (mul_pos hd pos).le
  apply le_trans _ (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg m))
  rw [mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => row y)

/-- Finite discrepancy for the original incidence weights. -/
theorem discrepancy (Y X b d t : ℕ) (P : Finset ℕ) (ht : 1 ≤ t)
    (pos : 0 < (shell Y X b d).mass) :
    |listCost Y X b d t P - density t P| ≤
      (↑(2^(t-1) : ℕ) : ℝ) * (shell Y X b d).breakCost := by
  simpa only [div_one] using
    (selected_bound Y X b d t P (shell Y X b d).targets ht
      (δ:=1) zero_lt_one pos (Subset.refl _) (by rw [one_mul]; exact le_rfl))

/-- Uniform over all selections of whole trees carrying a fixed positive
fraction of the original mass, and over all residue tests. -/
theorem uniform_selected {Y b : ℕ → ℕ} (h : Tall Y b) (t : ℕ) (ht : 1 ≤ t)
    {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ d in atTop, ∀ S : Finset ℕ, S ⊆ (highWindow Y b d).targets →
      δ * (highWindow Y b d).mass ≤ (∑ y ∈ S, (highWindow Y b d).n y) →
      ∀ P : Finset ℕ, |freq (highWindow Y b d) S t P - density t P| < ε := by
  have lim := ((high_break h).const_mul (↑(2^(t-1) : ℕ) : ℝ)).div_const δ
  rw [mul_zero, zero_div] at lim
  filter_upwards [h.good, lim.eventually (gt_mem_nhds he)] with d good small
  intro S sub large P
  exact (selected_bound (Y d) (roof (Y d) d) (b d) d t P S ht hd
    good.1 sub large).trans_lt small

/-- Paper II §4. Fixed low bits are uniform on the odd classes.
No growing-width assumption is needed. -/
theorem uniform {Y b : ℕ → ℕ} (h : Tall Y b) (t : ℕ) (ht : 1 ≤ t) (P : Finset ℕ) :
    Tendsto (fun d => listCost (Y d) (roof (Y d) d) (b d) d t P)
      atTop (𝓝 (density t P)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have lim := (high_break h).const_mul (↑(2^(t-1) : ℕ) : ℝ)
  rw [mul_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [h.good] with d hd
  rw [Real.dist_eq]
  exact discrepancy _ _ _ _ _ _ ht hd.1

/-- The depth threshold may be chosen before the residue test. -/
theorem uniform_all_tests {Y b : ℕ → ℕ} (h : Tall Y b) (t : ℕ) (ht : 1 ≤ t)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d in atTop, ∀ P : Finset ℕ,
      |listCost (Y d) (roof (Y d) d) (b d) d t P - density t P| < ε := by
  have lim := (high_break h).const_mul (↑(2^(t-1) : ℕ) : ℝ)
  rw [mul_zero] at lim
  filter_upwards [h.good, lim.eventually (gt_mem_nhds he)] with d hd small
  intro P
  exact (discrepancy _ _ _ _ _ P ht hd.1).trans_lt small

end PaperII.LowBits

#print axioms PaperII.LowBits.discrepancy
#print axioms PaperII.LowBits.uniform
#print axioms PaperII.LowBits.uniform_all_tests
#print axioms PaperII.LowBits.uniform_selected
