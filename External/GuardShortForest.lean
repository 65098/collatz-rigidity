-- Lean 4.30.0-rc2. Local mass only, clean in every generation, rich descendant cylinders.
import IslandPortDeadline
import BandGrid
namespace GuardShortForest
open GuardBloomCost GuardBloomWindow GuardSourceTower GuardSourceGrid Filter Classical
open IslandPortGrove (nextSet)
open IslandPortTrim (bill)
noncomputable section

def forest (E : ℕ → Finset ℕ) (H w Q : ℕ) : ℕ → ℕ → Finset ℕ
  | 0 => BandClean.clean E H
  | d+1 => nextSet (forest E H w Q d) w Q
def balance (E : ℕ → Finset ℕ) (h : ℕ) := M h-total E h
def budget (w Q d : ℕ) := reserve+d*bill w Q

variable {E : ℕ → Finset ℕ} {H w Q d h x : ℕ}
theorem base (E : ℕ → Finset ℕ) (H w Q d h : ℕ) :
    forest E H w Q d h ⊆ BandClean.clean E H h := by
  induction d with
  | zero => exact Finset.Subset.refl _
  | succ d ih => exact (Finset.filter_subset _ _).trans ih
theorem inside (p : x∈forest E H w Q d h) :
    h<H ∧ x∈DepthPool.pool h ∧ x∉E h := by
  obtain ⟨a,b⟩ := Finset.mem_sdiff.mp (base _ _ _ _ _ _ p)
  refine ⟨?_,GuardBloomWindow.sub H h a,b⟩
  by_contra l
  simp [clip,l] at a

theorem fee (E : ℕ → Finset ℕ) (H w Q d : ℕ) :
    total (BandClean.clean E H) H ≤ total (forest E H w Q d) H + d*bill w Q := by
  induction d with
  | zero => simp [forest]
  | succ d ih =>
    have t := IslandPortTrim.trim (S:=forest E H w Q d)
      (fun h _ e => fitsPool h (inside e).2.1) w Q H
    rw [forest,Nat.cast_succ];linarith

theorem balance_le (E : ℕ → Finset ℕ) (H : ℕ) :
    balance E H ≤ total (BandClean.clean E H) H := by
  unfold balance M total
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i m
  rw [sub_le_iff_le_add]
  have z : DepthPool.pool i ⊆ BandClean.clean E H i ∪ E i := by
    intro x v
    simp [BandClean.clean,clip,Finset.mem_range.mp m,v]
  unfold mass
  rw [← add_div,← Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    ((Finset.card_le_card z).trans (Finset.card_union_le _ _))) (by positivity)

theorem select {N : ℕ} (l : N≤H) (a : balance E N+budget w Q d<balance E H) :
    ∃ h, N≤h ∧ h<H ∧ 2^(h+1)<(h+1)^2*(forest E H w Q d h).card := by
  by_contra! b
  let S := forest E H w Q d
  let A := BandClean.clean E H
  have z : total A H - total A N + (total E H-total E N) ≥ M H-M N := by
    unfold M total
    rw [← Finset.sum_Ico_eq_sub _ l,← Finset.sum_Ico_eq_sub _ l,← Finset.sum_Ico_eq_sub _ l,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i m
    have z : DepthPool.pool i ⊆ A i ∪ E i := by
      intro x v
      simp [A,BandClean.clean,clip,(Finset.mem_Ico.mp m).2,v]
    unfold mass
    rw [← add_div,← Nat.cast_add]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
      ((Finset.card_le_card z).trans (Finset.card_union_le _ _))) (by positivity)
  have t : total S H-total S N≤reserve := by
    unfold total;rw [← Finset.sum_Ico_eq_sub _ l]
    apply le_trans _ (rents.sum_le_tsum (Finset.Ico N H) (fun _ _ => by unfold rent;positivity))
    apply Finset.sum_le_sum
    intro i m
    obtain ⟨u,v⟩ := Finset.mem_Ico.mp m
    unfold mass rent S
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    exact_mod_cast b i u v
  have g : total S N≤total A N := by
    unfold total;apply Finset.sum_le_sum
    intro i _
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card (base E H w Q d i)))
      (by positivity)
  have k : total A H≤total S H+d*bill w Q := fee E H w Q d
  unfold balance budget at a
  linarith only [a,k,g,t,z]

def Group (E : ℕ → Finset ℕ) (H w Q d h x r j : ℕ) (A : Finset ℕ) :=
  h+w+Q<j ∧ j<H ∧ 2^(j-(h+w)) < A.card*(j-(h+w)+1)^2 ∧
  ∀ y∈A, y∈forest E H w Q d j ∧ y%2^(h+1+w)=x+2^(h+1)*r ∧
    Inherits h x y ∧ OrbitWindows.Boundary y
theorem branch {H w Q d h x r : ℕ} (t : x∈forest E H w Q (d+1) h) (l : r<2^w) :
    ∃ j A, Group E H w Q d h x r j A := by
  obtain ⟨j,b,e⟩ := (Finset.mem_filter.mp t).2 r l
  let A := IslandPortReturn.fiber (forest E H w Q d) (h+w) (x+2^(h+1)*r) j
  have size : 2^(j-(h+w)) < A.card*(j-(h+w)+1)^2 := by
    change (2:ℝ)^(j-(h+w))*IslandPortGrove.rent (j-(h+w)) < A.card at e
    unfold IslandPortGrove.rent at e
    rw [← mul_div_assoc,mul_one,div_lt_iff₀ (by positivity)] at e
    exact_mod_cast e
  have ne : A.Nonempty := by
    by_contra v
    rw [Finset.not_nonempty_iff_eq_empty.mp v] at size
    simp at size
  obtain ⟨z,v⟩ := ne
  refine ⟨j,A,b,(inside (Finset.mem_filter.mp v).1).1,size,?_⟩
  intro y v
  obtain ⟨m,p⟩ := Finset.mem_filter.mp v
  rw [show h+w+1=h+1+w by omega] at p
  have g := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (inside m).2.1).1).1).2
  refine ⟨m,p,?_,g.1.1.2⟩
  have a : x+2^(h+1)*(r+2^w*(y/2^(h+1+w)))=y := by
    rw [mul_add,← add_assoc,← mul_assoc,← pow_add,← p,Nat.mod_add_div]
  exact a ▸ inheritAll h x (r+2^w*(y/2^(h+1+w)))
#print axioms select
#print axioms branch
end
end GuardShortForest
