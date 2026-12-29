-- Lean 4.30.0-rc2. Lists selected after the absolute clocks and odds.
import GuardSourceClock
namespace GuardSourceResidue
open GuardSourceClock GuardMatchRows GuardMatchLines StripClock GateTest Filter Classical
noncomputable section

theorem count {h m : ℕ} {S : Finset ℕ} (e : m≤h)
    (g : ∀ x∈S, 2^h≤x ∧ x<2*2^h) (R : Finset ℕ) :
    (S.filter fun x => x%2^m∈R).card ≤ R.card*2^(h-m) := by
  let q := 2^(h-m)
  let f := fun x : ℕ => (x%2^m,x/2^m)
  have w : ((R ×ˢ Finset.Ico q (2*q))).card = R.card*2^(h-m) := by
    rw [Finset.card_product,Nat.card_Ico,show 2*q-q=q by omega]
  rw [← w]
  apply Finset.card_le_card_of_injOn f
  · intro x a
    obtain ⟨z,v⟩ := Finset.mem_filter.mp a
    obtain ⟨l,u⟩ := g x z
    apply Finset.mem_product.mpr
    refine ⟨v,Finset.mem_Ico.mpr ⟨?_,?_⟩⟩
    · change q≤x/2^m
      rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos _)]
      unfold q;rw [← pow_add,Nat.sub_add_cancel e];exact l
    change x/2^m<2*q
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    unfold q;rw [mul_assoc,← pow_add,Nat.sub_add_cancel e];exact u
  intro x _ y _ a
  have r : x%2^m=y%2^m := congrArg Prod.fst a
  have v : x/2^m=y/2^m := congrArg Prod.snd a
  have z := Nat.mod_add_div x (2^m)
  rw [r,v,Nat.mod_add_div] at z
  exact z.symm

theorem bound {h m : ℕ} {S : Finset ℕ} (e : m≤h)
    (g : ∀ x∈S, 2^h≤x ∧ x<2*2^h) (R : Finset ℕ) :
    ((S.filter fun x => x%2^m∈R).card:ℝ)/2^h ≤ (R.card:ℝ)/2^m := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have y := Nat.mul_le_mul_right (2^m) (count e g R)
  rw [mul_assoc,← pow_add,Nat.sub_add_cancel e] at y
  exact_mod_cast y

def price (j : ℕ) (m : ℕ → ℕ) (R : ℕ → Finset ℕ) :=
  ∑ h ∈ rows j, ((R h).card:ℝ)/2^(m h)
def rest (S : ℕ → Finset ℕ) (m : ℕ → ℕ) (R : ℕ → Finset ℕ) (h : ℕ) :=
  (S h).filter fun x => x%2^(m h)∉R h

theorem prune {j I J A B : ℕ} {S : ℕ → Finset ℕ} (g : Common j I J A B S)
    (m : ℕ → ℕ) (u : ∀ h∈rows j, m h≤h) (R : ℕ → Finset ℕ) :
    Weight j S ≤ price j m R + Weight j (rest S m R) := by
  unfold Weight price rest
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro h a
  have v (x : ℕ) (p : x∈S h) : 2^h≤x ∧ x<2*2^h := by
    obtain ⟨l,t⟩ := Finset.mem_filter.mp (g h a x p).1
    exact ⟨t.1.1.1,Finset.mem_range.mp l⟩
  apply le_trans _ (add_le_add (bound (u h a) v (R h)) le_rfl)
  rw [← add_div,← Nat.cast_add,Finset.card_filter_add_card_filter_not]

theorem forced (bad : ∃ x, 0<x ∧ ¬Converges x) (b : ℕ → ℝ) (s : Summable b) :
    ∃ᶠ j in atTop, ∃ I J A B S, Common j I J A B S ∧
      ∀ m : ℕ → ℕ, (∀ h∈rows j, m h≤h) → ∀ R : ℕ → Finset ℕ,
      (span (last j):ℝ)^2 * price j m R ≤ b j →
      b j < (span (last j):ℝ)^2*Weight j (rest S m R) := by
  apply (GuardSourceClock.forced bad _ (s.mul_left 2)).mono
  rintro j ⟨I,J,A,B,S,g,v⟩
  refine ⟨I,J,A,B,S,g,fun m u R r => ?_⟩
  have z := v.trans_le (mul_le_mul_of_nonneg_left (prune g m u R) (sq_nonneg _))
  linarith

theorem thick (bad : ∃ x, 0<x ∧ ¬Converges x) (b : ℕ → ℝ) (s : Summable b) (p : ∀ i, 0≤b i) :
    ∃ᶠ j in atTop, ∃ I J A B S, Common j I J A B S ∧
    ∃ h∈rows j, ∃ x∈S h, ∀ m≤h,
      (S h).card ≤ 2^m*((S h).filter fun y => y%2^m=x%2^m).card ∧
      b j < (span (last j):ℝ)^2*2^j*(((S h).image fun y => y%2^m).card/((2:ℝ)^m)) := by
  apply (GuardSourceClock.forced bad _ (s.add (summable_geometric_of_lt_one
    (by norm_num : (0:ℝ)≤1/2) (by norm_num)))).mono
  rintro j ⟨I,J,A,B,S,g,v⟩
  have ne : (rows j).Nonempty := ⟨2^j,Finset.mem_Ico.mpr ⟨le_rfl,by rw [pow_succ];have := Nat.two_pow_pos j;omega⟩⟩
  obtain ⟨h,a,t⟩ := Finset.exists_max_image (rows j) (fun h => ((S h).card:ℝ)/2^h) ne
  have e := Finset.sum_le_sum t
  rw [Finset.sum_const,nsmul_eq_mul,show (rows j).card=2^j by unfold rows;rw [Nat.card_Ico,pow_succ];omega,
    Nat.cast_pow,Nat.cast_ofNat] at e
  have z := v.trans_le (mul_le_mul_of_nonneg_left e (sq_nonneg _))
  rw [← mul_assoc] at z
  have q : (S h).Nonempty := by
    by_contra! y
    rw [y] at z
    simp at z
    have := p j; have d : (0:ℝ)<((2:ℝ)^j)⁻¹ := by positivity
    linarith
  obtain ⟨x,p,w⟩ := PrefixTree.branch _ h q
  refine ⟨I,J,A,B,S,g,h,a,x,p,fun m u => ⟨w m u,?_⟩⟩
  have l (y : ℕ) (p : y∈S h) : 2^h≤y ∧ y<2*2^h := by
    obtain ⟨v,r⟩ := Finset.mem_filter.mp (g h a y p).1
    exact ⟨r.1.1.1,Finset.mem_range.mp v⟩
  have c := bound u l ((S h).image fun y => y%2^m)
  rw [Finset.filter_true_of_mem (fun i e => Finset.mem_image_of_mem _ e)] at c
  exact lt_of_lt_of_le (lt_trans (lt_add_of_pos_right _ (by positivity)) z)
    (mul_le_mul_of_nonneg_left c (by positivity))
#print axioms forced
#print axioms thick
end
end GuardSourceResidue
