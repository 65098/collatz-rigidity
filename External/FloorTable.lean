import FloorForce

/-! Fully finite first-passage tables. Certification is tested at most D
steps after the crossing, and the target list may vary with the scale. -/
namespace FloorTable
open Finset CrossScale Q3ShellCount GateTest
variable {h k b D : ℕ} {E : Finset ℕ}

def shell (k : ℕ) := Ico (2^(k-1)) (2^k)

def unproved (D y : ℕ) : Bool := decide (1 ∉ (range (D+1)).image (run y))

def times (h k D b : ℕ) := (range (10*h+19)).filter fun j =>
  (∀ i ∈ range j, 2^k ≤ run b i) ∧ run b j ∈ shell k ∧ unproved D (run b j)

def row (h k D b : ℕ) := (times h k D b).image (run b)
def points (h k D : ℕ) := (box h).biUnion (row h k D)
def miss (h k D : ℕ) (E : Finset ℕ) :=
  (box h).filter fun b => ¬row h k D b ⊆ E

theorem subset : points h k D ⊆ shell k := by
  intro y hy
  obtain ⟨b,_,e⟩ := mem_biUnion.mp hy
  obtain ⟨j,m,rfl⟩ := mem_image.mp e
  exact (mem_filter.mp m).2.2.1

theorem cover : miss h k D (points h k D) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro b hb
  obtain ⟨p,q⟩ := mem_filter.mp hb
  exact q (fun y hy => mem_biUnion.mpr ⟨b,p,hy⟩)

theorem survive (p : 0<k) (a : k≤h) : FloorForce.escaped h k E ⊆ miss h k D E := by
  intro b hb
  obtain ⟨m,_,j,t,v,w,n,c⟩ := FloorForce.cross p a hb
  refine mem_filter.mpr ⟨m,fun sub => n (sub (mem_image.mpr ⟨j,?_,rfl⟩))⟩
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_,w,?_⟩
  · simpa using v
  simp only [unproved,decide_eq_true_eq]
  intro t
  obtain ⟨i,_,e⟩ := mem_image.mp t
  exact c ⟨i,e⟩

theorem empty (g : ∀ x, 0<x → Converges x) (k : ℕ) :
    ∃ D, ∀ h, points h k D = ∅ := by
  have t : ∀ y ∈ shell k, ∃ i, run y i=1 := by
    intro y hy
    exact g _ ((Nat.two_pow_pos _).trans_le (mem_Ico.mp hy).1)
  choose! d p using t
  refine ⟨(shell k).sup d,?_⟩
  intro h
  apply eq_empty_of_forall_notMem
  intro y hy
  obtain ⟨b,_,e⟩ := mem_biUnion.mp hy
  obtain ⟨j,m,rfl⟩ := mem_image.mp e
  obtain ⟨_,_,w,u⟩ := mem_filter.mp m
  rw [unproved,decide_eq_true_eq] at u
  exact u (mem_image.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le (le_sup w)),p _ w⟩)

theorem force (a : ∃ x, 0<x ∧ ¬Converges x) :
    ∃ δ : ℝ, 0<δ ∧ ∃ K : ℕ, ∀ k ≥ K, ∀ h ≥ k, ∀ D, ∀ E : Finset ℕ,
      E ⊆ shell k → (E.card:ℝ)/2^k ≤ δ →
      δ < ((miss h k D E).card:ℝ)/2^h := by
  obtain ⟨δ,p,K,u⟩ := FloorForce.force a
  refine ⟨δ,p,K+1,?_⟩
  intro k hk h hh D E w t
  exact (u k (by omega) h hh E w t).trans_le (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (survive (by omega : 0<k) hh))) (by positivity))

def Sparse : Prop := ∀ ε : ℝ, 0<ε → ∀ K : ℕ, ∃ k ≥ K, ∃ h ≥ k, ∃ D,
  ((points h k D).card:ℝ)/2^k ≤ ε

def Residual : Prop := ∀ ε : ℝ, 0<ε → ∀ K : ℕ, ∃ k ≥ K, ∃ h ≥ k, ∃ D,
  ∃ E ⊆ shell k, (E.card:ℝ)/2^k ≤ ε ∧ ((miss h k D E).card:ℝ)/2^h ≤ ε

theorem relax (a : Sparse) : Residual := by
  intro ε p K
  obtain ⟨k,l,h,d,D,t⟩ := a ε p K
  exact ⟨k,l,h,d,D,points h k D,subset,t,by simpa [cover] using p.le⟩

theorem sufficient (a : Residual) : ∀ x, 0<x → Converges x := by
  intro x hx
  by_contra n
  obtain ⟨δ,p,K,t⟩ := force ⟨x,hx,n⟩
  obtain ⟨k,l,h,d,D,E,w,u,v⟩ := a δ p K
  exact (t k l h d D E w u).not_ge v

theorem sparse (a : ∀ x, 0<x → Converges x) : Sparse := by
  intro ε p K
  obtain ⟨D,t⟩ := empty a K
  exact ⟨K,le_rfl,K,le_rfl,D,by simpa [t] using p.le⟩

theorem criterion : Residual ↔ ∀ x, 0<x → Converges x :=
  ⟨sufficient,fun a => relax (sparse a)⟩

theorem support : Sparse ↔ ∀ x, 0<x → Converges x :=
  ⟨fun a => sufficient (relax a),sparse⟩

#print axioms force
#print axioms criterion
#print axioms support
end FloorTable
