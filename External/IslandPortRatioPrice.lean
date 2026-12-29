-- Lean 4.30.0-rc2. Charge arbitrary individual success schedules, any weight.
import IslandPortRatioPredict
namespace IslandPortRatioPrice
open IslandPortRatioPredict IslandPortRatioChoice IslandPortRatioRect GuardDualTable
open ForestGateFamily StripRectThrough Finset Classical
noncomputable section
variable {n : ℕ} {F : Data n} {j r k : Fin (n+1)} {L R : Finset ℕ}
theorem forest (w : ℕ) (p : 1≤w) {A : Finset ℕ} {H i : ℕ}
    (a : A ⊆ range (2^H)) (l : i≤H) :
    (∑ x∈A, w^count i H x) ≤ (A.image (·%2^i)).card*(w+1)^(H-i) := by
  let P := A.image (·%2^i)
  let f := fun b => A.filter fun x => x%2^i=b
  have u : A=P.biUnion f := by
    ext x
    simp only [mem_biUnion,f,mem_filter]
    exact ⟨fun b => ⟨_,mem_image_of_mem _ b,b,rfl⟩,fun ⟨_,_,b,_⟩ => b⟩
  have d : Set.PairwiseDisjoint (P:Set ℕ) f := by
    intro b _ c _ e
    exact disjoint_left.mpr fun x s t => e ((mem_filter.mp s).2.symm.trans (mem_filter.mp t).2)
  conv_lhs => arg 1;rw [u]
  rw [sum_biUnion d,← smul_eq_mul,← sum_const]
  apply sum_le_sum
  intro b _
  exact tree w p l _ ((filter_subset _ _).trans a)
    (fun x s y t => (mem_filter.mp s).2.trans (mem_filter.mp t).2.symm)

theorem charge {A : Finset ℕ} {f : ℕ → ℕ} (l : F.h k<F.h r)
    (p : ∀ v∈A, rep F j r k v (f v)) {w : ℕ} (b : 1≤w) :
    (∑ v∈A, w^count (I F k) (I F r) (f v)) ≤
      ((A.image f).image (prior F k)).card*(w+1)^(F.h r-F.h k) := by
  have a : A.image f ⊆ range (2^I F r) := by
    intro x t
    obtain ⟨v,o,rfl⟩ := mem_image.mp t
    obtain ⟨_,_,_,_,_,_,_,_,_,m,_,_,_,z⟩ := p v o
    rw [← z,I,← m];exact mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))
  have u : Set.InjOn f A := by
    intro i t v c e
    exact IslandPortRatioRect.unique l (p i t) (by rw [e];exact p v c)
  have q := forest w b (i:=I F k) a (by unfold I stop;omega)
  rw [sum_image u] at q
  exact q.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by unfold I stop;omega)))

theorem consequence (d : Box F j r k L R) {f : ℕ → ℕ} (l : F.h k<F.h r)
    (p : ∀ v∈R, rep F j r k v (f v)) {w : ℕ} (b : 1≤w)
    (m : ℕ) (h : ∀ v∈R, m≤count (I F k) (I F r) (f v)) :
    2^(F.h r-F.h k-n/4)*w^m ≤
      ((R.image f).image (prior F k)).card*(w+1)^(F.h r-F.h k) := by
  apply le_trans _ (charge l p b)
  apply (Nat.mul_le_mul_right _ d.2.2.2.1).trans
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum fun v t => Nat.pow_le_pow_right b (h v t)
#print axioms consequence
end
end IslandPortRatioPrice
