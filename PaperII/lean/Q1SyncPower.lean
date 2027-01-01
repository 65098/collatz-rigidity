import Q1SyncShift

/-! Pull the uniform cylinder estimate back to a single true tree.
    The terminal h layers are not swallowed by the low-bit error. -/
noncomputable section
namespace Q1Sync
open Finset RankAudit RankAudit.Clock
open scoped Classical

def missing (T : Finset ℕ) (h : ℕ) :=
  T.filter fun x => 3^h ∣ x ∧ x / 3^h ∉ T

def over (T : Finset ℕ) (y d h : ℕ) :=
  T.filter fun x => ∃ r ≤ d, d < r+h ∧ S^[r] x = y

theorem missing_one (T : Finset ℕ) : missing T 1 = holes T := by
  simp [missing,holes]

theorem over_one (T : Finset ℕ) (y d : ℕ) : over T y d 1 = top T y d := by
  ext x
  simp only [over,top,mem_filter]
  constructor
  · rintro ⟨hx,r,rd,dr,h⟩
    have e : r=d := by omega
    exact ⟨hx,e ▸ h⟩
  · rintro ⟨hx,h⟩
    exact ⟨hx,d,le_rfl,by omega,h⟩

theorem pow_iff (x t h : ℕ) (m : 3^h ∣ x) :
    (x/3^h)%2^t ∈ badPow t h ↔ ¬ Sync x (x/3^h) t h := by
  have ht : (x/3^h)%2^t < 2^t := Nat.mod_lt _ (by positivity)
  have u := lift_sync t h (3^h*((x/3^h)%2^t)) ((x/3^h)%2^t) ((x/3^h)/2^t)
  rw [mul_left_comm (2^t) (3^h),← mul_add,Nat.mod_add_div,Nat.mul_div_cancel' m] at u
  simp only [badPow,bad,mem_filter,mem_range,ht,true_and,zero_add,u]

theorem missing_bound (y X b d h t : ℕ) (hy : y%2=1) :
    let T := tree y X b d
    (missing T h).card ≤ (early T y t).card + (over T y d h).card +
      (divided T (badPow t h) (3^h) t).card := by
  let T := tree y X b d
  have sub : missing T h ⊆ (early T y t ∪ over T y d h) ∪ divided T (badPow t h) (3^h) t := by
    intro x hx
    obtain ⟨mx,dv,miss⟩ := mem_filter.mp hx
    obtain ⟨xb,xo,r,rb,rd,hr⟩ := mem_tree.mp mx
    by_cases e : r < t
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mx,r,e,hr⟩))
    by_cases g : d < r+h
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mx,r,rd,g,hr⟩))
    apply mem_union_right
    refine mem_filter.mpr ⟨mx,dv,(pow_iff x t h dv).mpr ?_⟩
    intro hsync
    have o : x/3^h%2=1 := by
      have u : ¬2 ∣ x/3^h := fun a => (show ¬2 ∣ x by omega)
        (dvd_trans a (Nat.div_dvd_of_dvd dv))
      omega
    have z := transfer xo o hy hr (le_of_not_gt e) hsync
    exact miss (mem_tree.mpr ⟨(Nat.div_le_self _ _).trans xb,o,r+h,by omega,by omega,z⟩)
  exact ((card_le_card sub).trans (card_union_le _ _)).trans
    (Nat.add_le_add_right (card_union_le _ _) _)

def factor (t h : ℕ) : ℝ := (3:ℝ)^h * 2^t

theorem div_real (T P : Finset ℕ) (t h : ℕ) :
    ((divided T P (3^h) (t+1)).card : ℝ) ≤
      2 * proportion (t+1) P / (3:ℝ)^h * T.card + factor t h * (breaks T).card := by
  have e : factor t h * ((divided T P (3^h) (t+1)).card : ℝ) ≤
      (T.card:ℝ)*P.card + factor t h * (factor t h * (breaks T).card) := by
    unfold factor
    exact_mod_cast div_bound T P (3^h) t
  apply le_of_mul_le_mul_left _ (show 0 < factor t h by unfold factor; positivity)
  apply e.trans
  rw [mul_add]
  refine le_of_eq (congrArg (· + factor t h * (factor t h * (breaks T).card)) ?_)
  unfold factor proportion
  rw [pow_succ]
  field_simp

theorem on_tree (y X b d h t : ℕ) (hy : y%2=1) :
    let T := tree y X b d
    ((missing T h).card : ℝ) ≤ (early T y (t+1)).card + ((over T y d h).card:ℝ) +
      (2 * proportion (t+1) (badPow (t+1) h) / (3:ℝ)^h * T.card +
        factor t h * (breaks T).card) := by
  intro T
  have q : ((missing T h).card : ℝ) ≤ (early T y (t+1)).card + ((over T y d h).card:ℝ) +
      (divided T (badPow (t+1) h) (3^h) (t+1)).card := by
    exact_mod_cast missing_bound y X b d h (t+1) hy
  exact q.trans (add_le_add le_rfl (div_real T _ t h))

#print axioms pow_iff
#print axioms missing_bound
#print axioms div_real
#print axioms on_tree
end Q1Sync
