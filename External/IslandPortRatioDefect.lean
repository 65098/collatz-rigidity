-- Lean 4.30.0-rc2. Exact finite Turan inequality for a symmetric reflexive conflict.
import IslandPortRatioCluster
namespace IslandPortRatioDefect
open Finset Classical
noncomputable section
def nb (E : ℕ → ℕ → Prop) (V : Finset ℕ) (v : ℕ) := V.filter (E v)
def mass (E : ℕ → ℕ → Prop) (V : Finset ℕ) := ∑ v∈V, (nb E V v).card
theorem joinSq {a b k s : ℕ} (h : a^2≤k*s) :
    (a+b)^2≤(k+1)*(s+b^2) := by
  by_cases u : k=0
  · subst k
    simp at h
    simp [h]
  have w : 2*(a:ℤ)*b≤(k:ℤ)*b^2+s := by
    apply le_of_mul_le_mul_left _ (show (0:ℤ)<k by omega)
    have p : (a:ℤ)^2≤(k:ℤ)*s := by exact_mod_cast h
    nlinarith only [p,sq_nonneg ((a:ℤ)-k*b)]
  have r : 2*a*b≤k*b^2+s := by exact_mod_cast w
  nlinarith only [r,h]

theorem turan (E : ℕ → ℕ → Prop) (e : ∀ v,E v v) (p : ∀ v w,E v w → E w v)
    (k : ℕ) (V : Finset ℕ) (h : ∀ T⊆V,(∀ v∈T,∀ w∈T,E v w → v=w) → T.card≤k) :
    V.card^2≤k*mass E V := by
  induction k generalizing V with
  | zero =>
    by_cases a : V.Nonempty
    · obtain ⟨v,m⟩ := a
      have b := h {v} (singleton_subset_iff.mpr m) (by simp)
      simp at b
    simp [not_nonempty_iff_eq_empty.mp a]
  | succ k ih =>
    by_cases a : V.Nonempty
    · obtain ⟨v,t,r⟩ := exists_min_image V (fun w => (nb E V w).card) a
      let B := nb E V v
      let S := V \ B
      have f : B⊆V := filter_subset _ _
      have m : S⊆V := sdiff_subset
      have l : S.card^2≤k*mass E S := by
        apply ih
        intro T q d
        have g : ∀ w∈T,¬E v w := fun w u o =>
          (mem_sdiff.mp (q u)).2 (mem_filter.mpr ⟨m (q u),o⟩)
        have x : v∉T := fun u => g v u (e v)
        have y := h (insert v T) (insert_subset t (q.trans m)) (by
          intro b i c j o
          rcases mem_insert.mp i with rfl|i0 <;> rcases mem_insert.mp j with rfl|j0
          · rfl
          · exact (g c j0 o).elim
          · exact (g b i0 (p _ _ o)).elim
          exact d b i0 c j0 o)
        rw [card_insert_of_notMem x] at y;omega
      have z : mass E S+B.card^2≤mass E V := by
        unfold mass
        conv_rhs => rw [← sum_sdiff f]
        apply Nat.add_le_add
        · exact sum_le_sum fun w _ => card_le_card (filter_subset_filter _ m)
        rw [pow_two,← smul_eq_mul,← sum_const]
        exact sum_le_sum fun w u => r w (f u)
      have c : S.card+B.card=V.card := card_sdiff_add_card_eq_card f
      exact (by rw [← c];exact joinSq l : V.card^2≤(k+1)*(mass E S+B.card^2)).trans
        (Nat.mul_le_mul_left _ z)
    simp [not_nonempty_iff_eq_empty.mp a]
#print axioms turan
end
end IslandPortRatioDefect
