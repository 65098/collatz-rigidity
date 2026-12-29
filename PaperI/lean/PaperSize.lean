import PaperNonunit

/-! The fixed-depth source set can be exponentially large. -/
namespace PaperSize
open Q1Retention Finset
def child (y x : ℕ) : Prop :=
  x % 2 = 1 ∧ x % 3 ≠ 0 ∧ 3*x ≤ 64*y ∧ S x = y

theorem pair {y : ℕ} (hy : y % 2 = 1) {j k : ℕ}
    (p : (2^(j+1)*y)%9 = 4 ∨ (2^(j+1)*y)%9=7)
    (q : (2^(k+1)*y)%9 = 4 ∨ (2^(k+1)*y)%9=7)
    (l : j < k) (u : k ≤ 5) :
    ∃ A : Finset ℕ, A.card=2 ∧ ∀ x ∈ A, child y x := by
  have f (i : ℕ) (h : i ≤ 5) (r : (2^(i+1)*y)%9 = 4 ∨ (2^(i+1)*y)%9=7) :
      ∃ x, child y x ∧ 3*x+1=2^(i+1)*y := by
    let x := (2^(i+1)*y-1)/3
    have d : 2 ∣ 2^(i+1)*y := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
    have e : 3*x+1=2^(i+1)*y := by unfold x; omega
    have odd : x%2=1 := by omega
    have bound := Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide : 0 < 2) (show i+1 ≤ 6 by omega))
    norm_num at bound
    exact ⟨x,⟨odd, by omega, by omega, PaperNonunit.step odd hy e⟩, e⟩
  obtain ⟨x,hx,ex⟩ := f j (by omega) p
  obtain ⟨z,hz,ez⟩ := f k u q
  have neq : x ≠ z := by
    have a := Nat.mul_lt_mul_of_pos_right
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (show j+1 < k+1 by omega)) (by omega : 0 < y)
    omega
  exact ⟨{x,z}, by simp [neq], by simp [hx,hz]⟩

theorem parents {y : ℕ} (hy : y % 2 = 1) (hu : y % 3 ≠ 0) :
    ∃ A : Finset ℕ, A.card=2 ∧ ∀ x ∈ A, child y x := by
  have r : y%9=1 ∨ y%9=2 ∨ y%9=4 ∨ y%9=5 ∨ y%9=7 ∨ y%9=8 := by omega
  rcases r with h|h|h|h|h|h
  · apply pair hy (j:=1) (k:=3) <;> first | decide | simp only [Nat.mul_mod _ y 9, h]; decide
  · apply pair hy (j:=0) (k:=2) <;> first | decide | simp only [Nat.mul_mod _ y 9, h]; decide
  · apply pair hy (j:=1) (k:=5) <;> first | decide | simp only [Nat.mul_mod _ y 9, h]; decide
  · apply pair hy (j:=2) (k:=4) <;> first | decide | simp only [Nat.mul_mod _ y 9, h]; decide
  · apply pair hy (j:=3) (k:=5) <;> first | decide | simp only [Nat.mul_mod _ y 9, h]; decide
  · apply pair hy (j:=0) (k:=4) <;> first | decide | simp only [Nat.mul_mod _ y 9, h]; decide

theorem generation {y : ℕ} (o : y % 2 = 1) (u : y % 3 ≠ 0) (r : ℕ) :
    ∃ A : Finset ℕ, A.card = 2^r ∧
      ∀ x ∈ A, x%2=1 ∧ x%3≠0 ∧ 3^r*x ≤ 64^r*y ∧ S^[r] x = y := by
  induction r with
  | zero => exact ⟨{y}, by simp, by simp [o,u]⟩
  | succ r ih =>
    obtain ⟨A,c,b⟩ := ih
    have k : ∀ z ∈ A, ∃ B : Finset ℕ, B.card = 2 ∧ ∀ x ∈ B, child z x :=
      fun z h => parents (b z h).1 (b z h).2.1
    choose! B card spec using k
    have dis : (↑A : Set ℕ).PairwiseDisjoint B := by
      intro z hz w hw ne
      apply disjoint_left.mpr
      intro x zx wx
      exact ne ((spec z hz x zx).2.2.2.symm.trans (spec w hw x wx).2.2.2)
    refine ⟨A.biUnion B, ?_, ?_⟩
    · rw [card_biUnion dis, sum_congr rfl card]
      simp [c,pow_succ]
    intro x h
    obtain ⟨z,hz,hx⟩ := mem_biUnion.mp h
    obtain ⟨a,v,q,f⟩ := spec z hz x hx
    obtain ⟨_,_,g,t⟩ := b z hz
    refine ⟨a,v,?_,?_⟩
    · rw [pow_succ,pow_succ']
      linarith only [Nat.mul_le_mul_left (3^r) q, Nat.mul_le_mul_left 64 g]
    rw [Function.iterate_succ_apply,f,t]

theorem size {y r d X : ℕ} (o : y % 2 = 1) (u : y % 3 ≠ 0) (le : r ≤ d)
    (h : 64^r*y ≤ 3^r*X) :
    ∃ A : Finset ℕ, A.card = 2^r ∧ ∀ x ∈ A,
      TreeSidonHeight.source y d X x ∧ S^[r] x = y := by
  obtain ⟨A,c,b⟩ := generation o u r
  refine ⟨A,c,?_⟩
  intro x hx
  obtain ⟨a,v,m,t⟩ := b x hx
  exact ⟨⟨a,v,Nat.le_of_mul_le_mul_left (m.trans h) (by positivity),r,le,t⟩,t⟩

#print axioms size
end PaperSize
