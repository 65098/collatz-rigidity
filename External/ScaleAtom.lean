import ScaleBad
namespace ScaleAtom
open Finset Classical CrossScale NetGraph
noncomputable section
variable {N M x : ℕ} {A B : Finset ℕ}

/-- A nonempty connected component of the undirected internal graph avoiding 0 and 1. -/
def atom (N : ℕ) (A : Finset ℕ) := legal N A ∧ A.Nonempty ∧
  ∀ B, legal N B → B ⊆ A → B.Nonempty → B=A

def top (M : ℕ) (A : Finset ℕ) := A ∩ Ico M (2*M)
def atoms (N : ℕ) := (family N).filter (atom N)
def peak (M : ℕ) := (atoms (2*M)).sup fun A => (top M A).card

theorem erase (u : legal N A) (v : legal N B) : legal N (A \ B) := by
  refine ⟨sdiff_subset.trans u.1,fun z => u.2.1 (mem_sdiff.mp z).1,
    fun z => u.2.2.1 (mem_sdiff.mp z).1,?_⟩
  intro y a b
  rw [mem_sdiff,mem_sdiff,u.2.2.2 y a b,v.2.2.2 y a b]

theorem existsAt (u : legal N A) (v : x ∈ A) :
    ∃ B, atom N B ∧ x ∈ B ∧ B ⊆ A := by
  let D := (family N).filter fun B => x ∈ B ∧ B ⊆ A
  have t : A ∈ D := mem_filter.mpr ⟨member.mpr u,v,Subset.rfl⟩
  obtain ⟨C,f,g⟩ := exists_min_image D card ⟨A,t⟩
  obtain ⟨a,b,c⟩ := mem_filter.mp f
  have q := member.mp a
  refine ⟨C,⟨q,⟨x,b⟩,?_⟩,b,c⟩
  intro B w s n
  by_cases l : x ∈ B
  · exact eq_of_subset_of_card_le s (g B (mem_filter.mpr ⟨member.mpr w,l,s.trans c⟩))
  have r : C \ B ∈ D := mem_filter.mpr ⟨member.mpr (erase q w),mem_sdiff.mpr ⟨b,l⟩,sdiff_subset.trans c⟩
  have e := eq_of_subset_of_card_le (show C \ B ⊆ C from sdiff_subset) (g _ r)
  obtain ⟨y,j⟩ := n
  exact False.elim ((mem_sdiff.mp (e.symm ▸ s j : y ∈ C \ B)).2 j)

theorem full (u : atom N A) {P : ℕ → Prop} (p : x ∈ A) (v : P x)
    (h : ∀ y ∈ A, T y ∈ A → (P (T y) ↔ P y)) : ∀ y ∈ A, P y := by
  have a := u.1
  have b : legal N (A.filter P) := by
    refine ⟨(filter_subset ..).trans a.1,fun t => a.2.1 (mem_filter.mp t).1,
      fun t => a.2.2.1 (mem_filter.mp t).1,?_⟩
    intro y l r
    rw [mem_filter,mem_filter,a.2.2.2 y l r]
    by_cases w : y ∈ A
    · rw [h y w ((a.2.2.2 y l r).mpr w)]
    simp [w]
  have e := u.2.2 _ b (filter_subset ..) ⟨x,mem_filter.mpr ⟨p,v⟩⟩
  exact fun y t => (mem_filter.mp (e.symm ▸ t : y ∈ A.filter P)).2

theorem bound (u : atom (2*M) A) : (top M A).card ≤ peak M :=
  le_sup (f:=fun B => (top M B).card) (mem_filter.mpr ⟨member.mpr u.1,u⟩)

theorem peakBound {D : ℕ} (h : ∀ B, atom (2*M) B → D*(top M B).card ≤ M) :
    D*peak M ≤ M := by
  by_cases p : 0<D
  · rw [mul_comm,←Nat.le_div_iff_mul_le p]
    apply Finset.sup_le
    intro B a
    rw [Nat.le_div_iff_mul_le p,mul_comm]
    exact h B (mem_filter.mp a).2
  rw [show D=0 by omega,zero_mul];omega
#print axioms existsAt
end
end ScaleAtom
