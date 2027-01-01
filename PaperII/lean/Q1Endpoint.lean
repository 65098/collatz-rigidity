import Q1PrimeRank

/-! Exact, deterministic estimates valid for every finite set of positive naturals. -/
noncomputable section
open Finset
namespace RankAudit
open scoped Classical

def units (T : Finset ℕ) := T.filter fun x => ¬3 ∣ x
def breaks (T : Finset ℕ) := T.filter fun x => x + 2 ∉ T
def holes (T : Finset ℕ) := T.filter fun x => 3 ∣ x ∧ x / 3 ∉ T
def bottoms (T : Finset ℕ) := T.filter fun x => ¬ (3 ∣ x ∧ x / 3 ∈ T)
def steps (T : Finset ℕ) := T.filter fun x => 3 * x ∈ T
def cls (T : Finset ℕ) (i : ℕ) := T.filter fun x => x % 3 = i

theorem shift_le (T : Finset ℕ) (i j : ℕ)
    (h : ∀ x : ℕ, x % 3 = i → (x + 2) % 3 = j) :
    (cls T i).card ≤ (cls T j).card + (breaks T).card := by
  let A := (cls T i).filter fun x => x + 2 ∈ T
  have inc : cls T i ⊆ A ∪ breaks T := by
    intro x hx
    by_cases h' : x+2 ∈ T
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h'⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hx).1,h'⟩)
  have size : A.card ≤ (cls T j).card := by
    apply card_le_card_of_injOn (fun x : ℕ => x+2)
    · intro x hx
      have z := mem_filter.mp (show x ∈ A from hx)
      exact mem_filter.mpr ⟨z.2,h x (mem_filter.mp z.1).2⟩
    · intro x _ z _ he
      exact Nat.add_right_cancel he
  exact ((card_le_card inc).trans (card_union_le _ _)).trans (Nat.add_le_add size (le_refl _))

theorem cls_total (T : Finset ℕ) :
    (cls T 0).card + (cls T 1).card + (cls T 2).card = T.card := by
  have d : Disjoint (cls T 0) (cls T 1) := by
    simp only [disjoint_left,cls,mem_filter]
    omega
  have e : Disjoint (cls T 0 ∪ cls T 1) (cls T 2) := by
    simp only [disjoint_left,cls,mem_filter,mem_union]
    omega
  have f : cls T 0 ∪ cls T 1 ∪ cls T 2 = T := by
    ext x
    simp only [cls,mem_union,mem_filter]
    have : x%3 = 0 ∨ x%3 = 1 ∨ x%3 = 2 := by omega
    tauto
  rw [← card_union_of_disjoint d,← card_union_of_disjoint e,f]

theorem thirds (T : Finset ℕ) :
    2*T.card ≤ 3*(units T).card + 3*(breaks T).card ∧
    3*(units T).card ≤ 2*T.card + 3*(breaks T).card := by
  have e : (cls T 0).card + (units T).card = T.card := by
    simpa only [cls,units,Nat.dvd_iff_mod_eq_zero] using
      (card_filter_add_card_filter_not (s := T) (fun x : ℕ => 3 ∣ x))
  have a := shift_le T 0 2 (by omega)
  have b := shift_le T 2 1 (by omega)
  have c := shift_le T 1 0 (by omega)
  have z := cls_total T
  omega

theorem unit_lower (T : Finset ℕ) : (units T).card ≤ (cores T).card := by
  apply card_le_card
  intro x hx
  have z := mem_filter.mp hx
  exact mem_image.mpr ⟨x,z.1,core_of_unit z.2⟩

theorem bottom_hit (T : Finset ℕ) (hp : Pos T) (x : ℕ) (hx : x ∈ T) :
    core x ∈ cores (bottoms T) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases b : 3 ∣ x ∧ x/3 ∈ T
    · have w := hp x hx
      have h₁ := ih (x/3) (by omega) b.2
      have h₂ : core (x/3) = core x := by
        exact (core_three _).symm.trans (congrArg core (Nat.mul_div_cancel' b.1))
      exact h₂ ▸ h₁
    · exact mem_image_of_mem core (mem_filter.mpr ⟨hx,b⟩)

theorem core_le_bottom (T : Finset ℕ) (hp : Pos T) :
    (cores T).card ≤ (bottoms T).card := by
  have inc : cores T ⊆ cores (bottoms T) := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact bottom_hit T hp x hx
  exact (card_le_card inc).trans card_image_le

theorem bottom_size (T : Finset ℕ) :
    (bottoms T).card = (units T).card + (holes T).card := by
  have d : Disjoint (units T) (holes T) := by
    simp only [disjoint_left,units,holes,mem_filter]
    grind
  have e : bottoms T = units T ∪ holes T := by
    ext x
    simp only [bottoms,units,holes,mem_union,mem_filter]
    tauto
  rw [e, card_union_of_disjoint d]

theorem core_error (T : Finset ℕ) (h : Pos T) :
    |((cores T).card : ℝ) - 2/3*(T.card : ℝ)| ≤
        (breaks T).card + ((holes T).card : ℝ) := by
  obtain ⟨a,b⟩ := thirds T
  have c := unit_lower T
  have z := core_le_bottom T h
  rw [bottom_size] at z
  have l : 2*T.card ≤ 3*(cores T).card + 3*((breaks T).card + (holes T).card) := by omega
  have u : 3*(cores T).card ≤ 2*T.card + 3*((breaks T).card + (holes T).card) := by omega
  apply abs_le.mpr
  constructor
  · have w : 2*(T.card : ℝ) ≤ 3*(cores T).card + 3*((breaks T).card + ((holes T).card : ℝ)) := by exact_mod_cast l
    linarith
  · have w : 3*((cores T).card : ℝ) ≤ 2*T.card + 3*((breaks T).card + ((holes T).card : ℝ)) := by exact_mod_cast u
    linarith

theorem step_size (T : Finset ℕ) :
    (bottoms T).card + (steps T).card = T.card := by
  have e : (steps T).image (fun x => 3*x) = T.filter (fun x => 3 ∣ x ∧ x / 3 ∈ T) := by
    ext x
    simp only [steps,mem_image,mem_filter]
    constructor
    · rintro ⟨a,⟨ha,hm⟩,rfl⟩
      exact ⟨hm, dvd_mul_right _ _, by simpa using ha⟩
    · rintro ⟨hx,hd,hm⟩
      have eq := Nat.mul_div_cancel' hd
      exact ⟨x/3, ⟨hm,eq.symm ▸ hx⟩,eq⟩
  have k := card_filter_add_card_filter_not (s := T) (fun x => 3 ∣ x ∧ x/3 ∈ T)
  rw [← e, card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 3) h)] at k
  exact (Nat.add_comm _ _).trans k

def TwoLayers (T : Finset ℕ) : Prop :=
  ∀ x ∈ T, ∀ z ∈ T, core x = core z → x = z ∨ x = 3*z ∨ z = 3*x

theorem two_exact (T : Finset ℕ) (hp : Pos T) (h : TwoLayers T) :
    (cores T).card + (steps T).card = T.card := by
  have inj : Set.InjOn core ↑(bottoms T) := by
    intro x hx z hz e
    obtain ⟨a,b⟩ := mem_filter.mp (show x ∈ bottoms T from hx)
    obtain ⟨c,d⟩ := mem_filter.mp (show z ∈ bottoms T from hz)
    rcases h x a z c e with he|he|he
    · exact he
    · subst x
      exact (b ⟨dvd_mul_right _ _,by simpa using c⟩).elim
    · subst z
      exact (d ⟨dvd_mul_right _ _,by simpa using a⟩).elim
  have inc : cores (bottoms T) ⊆ cores T := image_mono core (filter_subset _ _)
  have m := card_le_card inc
  unfold cores at m
  rw [card_image_of_injOn inj] at m
  rw [Nat.le_antisymm (core_le_bottom T hp) m,step_size]

#print axioms core_error
#print axioms two_exact
end RankAudit
