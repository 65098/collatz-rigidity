-- Lean 4.30.0-rc2. Arbitrary witness selection and arbitrary lists of earlier residues.
import IslandPortRatioRect
namespace IslandPortRatioChoice
open IslandPortRatioRect IslandPortRatioTree StripRectThrough GuardDualTable
open ForestGateFamily Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ}
def I (F : Data n) (k : Fin (n+1)) := stop n (F.h k)
def prior (F : Data n) (k : Fin (n+1)) (x : ℕ) := x%2^I F k
theorem existsChoice (w : Box F j r k L R) :
    ∃ f : ℕ → ℕ, ∀ v∈R, rep F j r k v (f v) := by
  choose! f _ h using (fun v t => cover w (v:=v) t)
  exact ⟨f,h⟩

theorem price {A : Finset ℕ} {f : ℕ → ℕ} (l : F.h k<F.h r)
    (p : ∀ v∈A, rep F j r k v (f v)) :
    (∑ v∈A, 2^slots (A.image f) (I F r) (I F k) (f v)) ≤
      ((A.image f).image (prior F k)).card*2^(F.h r-F.h k) := by
  have a : A.image f ⊆ range (2^I F r) := by
    intro x b
    obtain ⟨v,t,rfl⟩ := mem_image.mp b
    obtain ⟨_,_,_,_,_,_,_,_,_,m,_,_,_,z⟩ := p v t
    rw [← z,I,← m];exact mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))
  have u : Set.InjOn f A := by
    intro i b v c e
    exact unique l (p i b) (by rw [e];exact p v c)
  have q := IslandPortRatioRect.sum _ (I:=I F k) a (by unfold I stop;omega)
  rw [sum_image u] at q
  exact q.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by unfold I stop;omega)))

theorem spread (w : Box F j r k L R) {f : ℕ → ℕ} (l : F.h k<F.h r)
    (p : ∀ v∈R, rep F j r k v (f v)) (m : ℕ)
    (h : ∀ v∈R, m+n/4≤slots (R.image f) (I F r) (I F k) (f v)) :
    ∃ V ⊆ R, 2^m≤V.card ∧ Set.InjOn (fun v => prior F k (f v)) V := by
  have b : 2^m≤((R.image f).image (prior F k)).card := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (F.h r-F.h k))
    apply le_trans _ (price l p)
    apply le_trans (b:=R.card*2^(m+n/4))
    · apply le_trans _ (Nat.mul_le_mul_right _ w.2.2.2.1)
      rw [← pow_add,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum fun v t => Nat.pow_le_pow_right (by decide) (h v t)
  rw [image_image] at b
  let g := fun v => prior F k (f v)
  let B := R.image g
  have a : ∀ x∈B, ∃ v∈R, g v=x := fun _ t => mem_image.mp t
  choose! z h0 e using a
  have q : Set.InjOn z B := by
    intro i t j s r
    exact (e i t).symm.trans ((congrArg g r).trans (e j s))
  refine ⟨B.image z, image_subset_iff.mpr h0, by rw [card_image_iff.mpr q];exact b,?_⟩
  intro i t j s r
  obtain ⟨x,u,rfl⟩ := mem_image.mp t
  obtain ⟨y,v,rfl⟩ := mem_image.mp s
  exact congrArg z ((e x u).symm.trans (r.trans (e y v)))
#print axioms price
#print axioms spread
end
end IslandPortRatioChoice
